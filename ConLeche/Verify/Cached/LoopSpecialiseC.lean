module

public import ConLeche.Verify.Cached.LoopMakeC
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.InferLemmas

public section

/-!
# Specialising a normalised body changes nothing of what it stands for

`specialiseM` replaces the recursors a body is stuck on by specialised ones: a different term for
the loop, the same unfolded.
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat}

/-- **A term of the loop at depth `d`**: well formed, and what it stands for is well scoped. -/
structure LTm (S : Array SpecRec) (d : Nat) (e : Expr) : Prop where
  ok : SpecOK S e 0
  ws : WScoped d (unspec S e)

theorem LTm.grow {S' : Array SpecRec} (hS : SpecsLe S S') {e : Expr} (h : LTm S d e) : LTm S' d e :=
  ⟨h.ok.grow hS, by rw [unspec_grow hS h.ok]; exact h.ws⟩

theorem LTm.of_WScoped {e : Expr} (h : WScoped d e) : LTm S d e :=
  ⟨SpecOK_WScoped h 0, by rw [unspec_WScoped h]; exact h⟩

/-- `r`, after a step, stands for what `e` stood for. -/
structure SameAs (s s' : CState) (e r : Expr) : Prop where
  ok : SpecOK s'.loops.specs r 0
  eq : unspec s'.loops.specs r = unspec s.loops.specs e

theorem SameAs.refl {s : CState} {e : Expr} (h : SpecOK s.loops.specs e 0) : SameAs s s e e :=
  ⟨h, rfl⟩

theorem getAppFn_ne_app (e : Expr) : ∀ f a, e.getAppFn ≠ .app f a := by
  intro f a
  induction e with
  | app g b ih _ => exact ih
  | _ => exact fun h => nomatch h

/-- At a head that is no specialised recursor, the head is well formed alone. -/
theorem SpecOK.head {e : Expr} {n : Nat} (h : SpecOK S e n) (hn : specNum? e.getAppFn = none) :
    SpecOK S e.getAppFn 0 ∧ ∀ a ∈ e.getAppArgs, SpecOK S a 0 := by
  rw [← mkAppN_getApp e, SpecOK_mkAppN] at h
  refine ⟨?_, h.2⟩
  have h₁ := h.1
  cases hf : e.getAppFn with
  | app f a => exact absurd hf (getAppFn_ne_app e f a)
  | fvar i ty =>
    rw [hf] at hn
    exact fun j hj => absurd hj (by rw [hn]; exact fun h => nomatch h)
  | _ => rw [hf] at h₁; exact h₁

theorem unspec_spine {e : Expr} (h : SpecOK S e 0) (hn : specNum? e.getAppFn = none) :
    unspec S e = mkAppN (unspec S e.getAppFn) (e.getAppArgs.map (unspec S)) := by
  have := unspec_mkAppN (h.head hn).1 e.getAppArgs
  rwa [mkAppN_getApp] at this

theorem SpecOK.head_zero {e : Expr} {n : Nat} (h : SpecOK S e n) (hn : specNum? e.getAppFn = none) :
    SpecOK S e 0 := by
  have := h.head hn
  rw [← mkAppN_getApp e, SpecOK_mkAppN]
  exact ⟨this.1.mono (Nat.zero_le _), this.2⟩

/-- The arguments of a loop term are loop terms. -/
theorem LTm.args (hF : OutsFull S) {e : Expr} (h : LTm S d e) : ∀ a ∈ e.getAppArgs, LTm S d a := by
  intro a ha
  cases hn : specNum? e.getAppFn with
  | none =>
    have hws := h.ws
    rw [unspec_spine h.ok hn, WScoped_mkAppN_iff] at hws
    exact ⟨(h.ok.head hn).2 a ha, hws.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
  | some i =>
    obtain ⟨sr, hi, -, hargs⟩ := h.ok.spine hn
    have hws := h.ws
    rw [unspec_spec_spine hn hi] at hws
    exact ⟨hargs a ha, SpecRec.term_WScoped (hF i sr hi) hws _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩

theorem set_map_eq {α β : Type} {f : α → β} {l : List α} {i : Nat} {a b : α} (h : l[i]? = some a)
    (hab : f b = f a) : (l.set i b).map f = l.map f := by
  rw [List.map_set, hab]
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_set]
  split
  · rename_i hn; subst hn
    obtain ⟨hlt, h⟩ := List.getElem?_eq_some_iff.mp h
    simp [h, hlt]
  · rfl

theorem MarkHead.app {f a : Expr} : MarkHead S (.app f a) ↔ MarkHead S f := Iff.rfl

theorem MarkHead.mkAppN {f : Expr} {as : List Expr} : MarkHead S (mkAppN f as) ↔ MarkHead S f := by
  unfold MarkHead; rw [getAppFn_mkAppN]

/-- A marker at the head is the head's: a term with another head has none. -/
theorem not_markHead {e : Expr} (h : specNum? e.getAppFn = none) : ¬ MarkHead S e := by
  rintro ⟨i, sr, hn, -⟩; rw [h] at hn; exact nomatch hn

/-- **`specialiseM` answers a term that stands for the same**, and puts no marker at its head. -/
theorem specialise_run (hE : LoopEnv env) : ∀ n : Nat,
    (∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → LTm s.loops.specs d e →
      specialiseM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r ∧
        (MarkHead s'.loops.specs r → MarkHead s.loops.specs e)) ∧
    (∀ (e r : Expr) (k : Nat) (a : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s →
      e.getAppArgs.reverse[k]? = some a → LTm s.loops.specs d a →
      specialiseArgM env.find? e k s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' a r) ∧
    (∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n → CSOK cfg eager env s → LTm s.loops.specs d e →
      (∃ sn j b, e.getAppFn = .proj sn j b) →
      specialiseHeadM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r ∧
        ¬ MarkHead s'.loops.specs r) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun e _ _ _ h => ?_, fun e _ _ _ _ _ h => ?_, fun e _ _ _ h => ?_⟩ <;>
      (exfalso; cases e <;> simp at h)
  | succ n ih =>
    obtain ⟨ihM, ihA, ihH⟩ := ih
    have hA : ∀ (e r : Expr) (k : Nat) (a : Expr) (s s' : CState), sizeOf e ≤ n + 1 →
        CSOK cfg eager env s → e.getAppArgs.reverse[k]? = some a → LTm s.loops.specs d a →
        specialiseArgM env.find? e k s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' a r := by
      intro e r k a s s' hsz hs hk ha h
      cases e with
      | app f b =>
        simp only [Expr.app.sizeOf_spec] at hsz
        simp only [getAppArgs, List.reverse_append, List.reverse_singleton, List.singleton_append] at hk
        cases k with
        | zero =>
          obtain rfl := Option.some.inj hk
          rw [specialiseArgM] at h
          obtain ⟨h₁, h₂, -⟩ := ihM b r s s' (by omega) hs ha h
          exact ⟨h₁, h₂⟩
        | succ k =>
          rw [specialiseArgM] at h
          exact ihA f r k a s s' (by omega) hs (by simpa using hk) ha h
      | _ => simp [getAppArgs] at hk
    have hH : ∀ (e r : Expr) (s s' : CState), sizeOf e ≤ n + 1 → CSOK cfg eager env s →
        LTm s.loops.specs d e → (∃ sn j b, e.getAppFn = .proj sn j b) →
        specialiseHeadM env.find? e s = .ok (r, s') → LStep cfg eager env s s' ∧ SameAs s s' e r ∧
          ¬ MarkHead s'.loops.specs r := by
      intro e r s s' hsz hs he hp h
      cases e with
      | app f a =>
        simp only [Expr.app.sizeOf_spec] at hsz
        simp only [getAppFn] at hp
        rw [specialiseHeadM] at h
        obtain ⟨f', s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        have hn : specNum? f.getAppFn = none := by
          obtain ⟨sn, j, b, hf⟩ := hp; rw [hf]; rfl
        have hf0 : SpecOK s.loops.specs f 0 := SpecOK.head_zero he.ok.1 hn
        have hws := he.ws
        rw [unspec_app hf0] at hws
        simp only [WScoped] at hws
        obtain ⟨hst, hsame, hnm⟩ := ihH f f' s s₁ (by omega) hs ⟨hf0, hws.1⟩ hp h₁
        refine ⟨hst, ⟨⟨hsame.ok.mono (Nat.zero_le _), he.ok.2.grow hst.le⟩, ?_⟩, hnm⟩
        rw [unspec_app hsame.ok, unspec_app hf0, hsame.eq, unspec_grow hst.le he.ok.2]
      | proj sn j b =>
        simp only [Expr.proj.sizeOf_spec] at hsz
        rw [specialiseHeadM] at h
        obtain ⟨b', s₁, h₁, h⟩ := run_bind.mp h
        obtain ⟨o, s₂, h₂, h⟩ := run_bind.mp h
        obtain ⟨rfl, rfl⟩ := run_pure.mp h
        have hws := he.ws
        simp only [unspec, unspecL, mkAppN, WScoped] at hws
        obtain ⟨hst, hsame, -⟩ := ihM b b' s s₁ (by omega) hs ⟨he.ok, hws⟩ h₁
        obtain ⟨hst₂, hf⟩ := foldProjsM_run hst.ok hE hsame.ok h₂
        refine ⟨hst.trans hst₂, ?_⟩
        have hu : unspec s.loops.specs (.proj sn j b) = .proj sn j (unspec s.loops.specs b) := rfl
        cases o with
        | some f =>
          obtain ⟨hok, heq, -, hnm⟩ := hf f rfl
          exact ⟨⟨hok, by rw [Option.getD_some, heq, hu, hsame.eq]; rfl⟩, hnm⟩
        | none =>
          refine ⟨⟨hsame.ok.grow hst₂.le, ?_⟩, not_markHead rfl⟩
          rw [Option.getD_none, hu, ← hsame.eq, ← unspec_grow hst₂.le hsame.ok]; rfl
      | _ => obtain ⟨sn, j, b, hf⟩ := hp; exact nomatch hf
    refine ⟨fun e r s s' hsz hs he h => ?_, hA, hH⟩
    have same : ∀ {s₁ : CState} {r₁ : Expr}, (pure e : CheckCM Expr) s = .ok (r₁, s₁) →
        LStep cfg eager env s s₁ ∧ SameAs s s₁ e r₁ ∧ (MarkHead s₁.loops.specs r₁ → MarkHead s.loops.specs e) :=
      fun h => by obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, .refl he.ok, id⟩
    rw [specialiseM] at h
    cases hf : e.getAppFn with
    | proj sn j b =>
      simp only [hf] at h
      obtain ⟨h₁, h₂, h₃⟩ := hH e r s s' hsz hs he ⟨_, _, _, hf⟩ h
      exact ⟨h₁, h₂, fun h => absurd h h₃⟩
    | const c us =>
      simp only [hf] at h
      cases hc : env.find? c with
      | none => simp only [hc] at h; exact same h
      | some ci =>
      cases ci with
      | recInfo cv mI rP isK rules =>
        simp only [hc] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlt, hsp⟩ := hcond
          have hfacts := specialisable_facts hc hsp
          obtain ⟨major, s₁, h₁, h⟩ := run_bind.mp h
          have hn : specNum? e.getAppFn = none := by rw [hf]; rfl
          rw [getAppArgsArr_size] at hlt h₁
          have hmaj : e.getAppArgs[mI]? = some e.getAppArgs[mI] := List.getElem?_eq_getElem hlt
          have hrev : e.getAppArgs.reverse[e.getAppArgs.length - 1 - mI]? = some e.getAppArgs[mI] := by
            rw [List.getElem?_reverse (by omega)]
            rw [show e.getAppArgs.length - 1 - (e.getAppArgs.length - 1 - mI) = mI by omega]
            exact hmaj
          have hargs := he.args hs.loops.fulls
          obtain ⟨hst, hsame⟩ := hA e major _ _ s s₁ hsz hs hrev
            (hargs _ (List.getElem_mem hlt)) h₁
          -- the arguments with the specialised major premise
          have hset : ((getAppArgsArr e).set! mI major).toList = e.getAppArgs.set mI major := by
            simp [Array.set!_eq_setIfInBounds, getAppArgsArr_toList]
          have hpre : ((getAppArgsArr e).extract 0 rP).toList = e.getAppArgs.take rP := by
            simp [getAppArgsArr_toList]
          have hle := hfacts.le
          have hokset : ∀ a ∈ (e.getAppArgs.set mI major).drop rP, SpecOK s₁.loops.specs a 0 := by
            intro a ha
            rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_drop ha) with ha | rfl
            · exact ((hargs a ha).ok).grow hst.le
            · exact hsame.ok
          have hmapset : (e.getAppArgs.set mI major).map (unspec s₁.loops.specs) =
              e.getAppArgs.map (unspec s.loops.specs) := by
            rw [← unspec_map_grow hst.le fun a ha => (hargs a ha).ok]
            exact set_map_eq hmaj (by rw [hsame.eq, unspec_grow hst.le (hargs _ (List.getElem_mem hlt)).ok])
          obtain ⟨hst₂, hok, heq, hnm⟩ := specAppM_run (d := d) hst.ok hE hfacts
            (by simp [getAppArgsArr_size]; omega)
            (by rw [hpre]; exact fun a ha => ((hargs a (List.mem_of_mem_take ha)).ok).grow hst.le)
            (by rw [hpre]; exact fun a ha => ((hargs a (List.mem_of_mem_take ha)).grow hst.le).ws)
            (by rw [hset]; exact hokset) (by rw [hset]; simp; omega) h
          refine ⟨hst.trans hst₂, ⟨hok, ?_⟩, fun h => absurd h hnm⟩
          rw [heq, hset, hpre]
          show mkAppN (mkAppN _ _) _ = _
          rw [unspec_spine he.ok hn, hf]
          rw [← mkAppN_append, List.append_assoc, List.take_append_drop, List.map_drop, hmapset,
            unspec_map_grow hst.le fun a ha => (hargs a (List.mem_of_mem_take ha)).ok,
            List.map_take, List.take_append_drop]
          rfl
        · exact same h
      | _ => simp only [hc] at h; exact same h
    | fvar i ty =>
      simp only [hf] at h
      obtain ⟨o, s₀, h₀, h⟩ := run_bind.mp h
      obtain ⟨rfl, hsp⟩ := specHeadM_run h₀
      cases o with
      | none => exact same h
      | some p =>
        obtain ⟨num, sr⟩ := p
        obtain ⟨hn, hi, hm⟩ := hsp num sr rfl
        simp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlt, -⟩ := hcond
          have hwf := hs.loops.specs num sr hi hm
          obtain ⟨major, s₁, h₁, h⟩ := run_bind.mp h
          rw [getAppArgsArr_size] at hlt h₁
          have hmaj : e.getAppArgs[sr.majorPos]? = some e.getAppArgs[sr.majorPos] :=
            List.getElem?_eq_getElem hlt
          have hrev : e.getAppArgs.reverse[e.getAppArgs.length - 1 - sr.majorPos]? =
              some e.getAppArgs[sr.majorPos] := by
            rw [List.getElem?_reverse (by omega)]
            rw [show e.getAppArgs.length - 1 - (e.getAppArgs.length - 1 - sr.majorPos) = sr.majorPos by omega]
            exact hmaj
          have hargs := he.args hs.loops.fulls
          obtain ⟨hst, hsame⟩ := hA e major _ _ s s₁ hsz hs hrev
            (hargs _ (List.getElem_mem hlt)) h₁
          have hset : ((getAppArgsArr e).set! sr.majorPos major).toList =
              e.getAppArgs.set sr.majorPos major := by
            simp [Array.set!_eq_setIfInBounds, getAppArgsArr_toList]
          have hkm : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
          have hokset : ∀ a ∈ (e.getAppArgs.set sr.majorPos major).drop sr.k,
              SpecOK s₁.loops.specs a 0 := by
            intro a ha
            rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_drop ha) with ha | rfl
            · exact ((hargs a ha).ok).grow hst.le
            · exact hsame.ok
          have hmapset : (e.getAppArgs.set sr.majorPos major).map (unspec s₁.loops.specs) =
              e.getAppArgs.map (unspec s.loops.specs) := by
            rw [← unspec_map_grow hst.le fun a ha => (hargs a ha).ok]
            exact set_map_eq hmaj (by rw [hsame.eq, unspec_grow hst.le (hargs _ (List.getElem_mem hlt)).ok])
          -- the prefix at the arguments
          have hprel : (sr.pre.map (instRevRangeAt ((getAppArgsArr e).any isOpen) ·
              (getAppArgsArr e) 0 sr.k)).toList =
              sr.pre.toList.map (·.instantiateLift (e.getAppArgs.take sr.k).reverse) := by
            rw [Array.toList_map]
            refine List.map_congr_left fun a _ => ?_
            rw [instRevRangeAt_eq fun hx a ha => any_isOpen_false hx a (List.mem_of_mem_take ha),
              getAppArgsArr_toList]
          have hvs : ∀ v ∈ (e.getAppArgs.take sr.k).reverse, SpecOK s.loops.specs v 0 :=
            fun v hv => (hargs v (List.mem_of_mem_take (List.mem_reverse.mp hv))).ok
          have hpreok : ∀ a ∈ sr.pre.toList.map (·.instantiateLift (e.getAppArgs.take sr.k).reverse),
              SpecOK s.loops.specs a 0 := fun a ha => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
            exact SpecOK.instantiateLift hvs 0 (hwf.ok b hb)
          have hpreu : (sr.pre.toList.map (·.instantiateLift (e.getAppArgs.take sr.k).reverse)).map
              (unspec s.loops.specs) = (sr.pre.toList.map (unspec s.loops.specs)).map
                (·.instantiateLift ((e.getAppArgs.map (unspec s.loops.specs)).take sr.k).reverse) := by
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun a ha => ?_
            simp only [Function.comp_apply]
            rw [unspec_instantiateLift hs.loops.outs hvs 0 (hwf.ok a ha), List.map_reverse, List.map_take]
          have hterm := unspec_spec_spine hn hi
          have hout : sr.out.instantiateLift ((e.getAppArgs.map (unspec s.loops.specs)).take sr.k).reverse =
              mkAppN (.const sr.recN sr.us) ((sr.pre.toList.map
                (·.instantiateLift (e.getAppArgs.take sr.k).reverse)).map (unspec s.loops.specs)) := by
            rw [hpreu, hwf.out, instantiateLift_mkAppN]; rfl
          have hprew : ∀ a ∈ sr.pre.toList.map (·.instantiateLift (e.getAppArgs.take sr.k).reverse),
              WScoped d (unspec s.loops.specs a) := fun a ha => by
            have hws := he.ws
            rw [hterm] at hws
            have := (SpecRec.term_rest (P := WScoped d) (fun f args h => WScoped_mkAppN_iff.mp h)
              (fun ps e h => (foldl_proj_WScoped ps e).mp h) hws).1
            rw [hout, WScoped_mkAppN_iff] at this
            exact this.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
          obtain ⟨hst₂, hok, heq, hnm⟩ := specAppM_run (d := d) hst.ok hE hwf.facts
            (by rw [Array.size_map]; exact hwf.size)
            (by rw [hprel]; exact fun a ha => (hpreok a ha).grow hst.le)
            (by rw [hprel]; exact fun a ha => by rw [unspec_grow hst.le (hpreok a ha)]; exact hprew a ha)
            (by rw [hset]; exact hokset)
            (by rw [hset]; simp; unfold SpecRec.majorPos at hlt; omega) h
          refine ⟨hst.trans hst₂, ⟨hok, ?_⟩, fun h => absurd h hnm⟩
          have hpos : sr.majorPos + 1 - sr.k = sr.mI - sr.rP + 1 := by unfold SpecRec.majorPos; omega
          rw [heq, hset, hprel, unspec_map_grow hst.le hpreok, List.map_drop, hmapset, hterm,
            SpecRec.term_eq, hout, ← mkAppN_append, hpos, List.drop_drop,
            show sr.k + (sr.mI - sr.rP + 1) = sr.majorPos + 1 by unfold SpecRec.majorPos; omega]
        · exact same h
    | _ => simp only [hf] at h; exact same h

end ConLeche.Cached

module

public import ConLeche.Unique.Core
public import ConLeche.Unique.Extend
public import ConLeche.Unique.RecTy
public import ConLeche.Unique.Bare
public import ConLeche.Unique.View
public import ConLeche.Unique.Run
public import ConLeche.Unique.Input
public import ConLeche.Unique.Pres
public import ConLeche.Unique.Avoid
public import ConLeche.Unique.Read
public import ConLeche.Unique.ReadPres
public import ConLeche.Unique.Iota
public import ConLeche.Unique.IotaRun
public import ConLeche.Unique.IotaIdx
public import ConLeche.Unique.ElimRun
public import ConLeche.Unique.LayoutRun
public import ConLeche.Unique.Plain
public import ConLeche.Unique.RunSig
public import ConLeche.Unique.RunSide
public import ConLeche.Unique.Ctor
public import ConLeche.Unique.PlainRun
public import ConLeche.Unique.Split
public import ConLeche.Unique.PosView
public import ConLeche.Unique.Walked
public import ConLeche.Unique.Head
public import ConLeche.Unique.RootTyN
public import ConLeche.Unique.WalkedN
public import ConLeche.Unique.Accept

/-!
# The uniqueness tier (task #643)

An accepted inductive block's interpretation is unique up to isomorphism.  `Unique/Core.lean`
is the set-level argument: two algebras with eliminators over one signature are isomorphic.
-/

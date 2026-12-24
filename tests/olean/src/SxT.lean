module
prelude
-- Guards task #683: a use of SxA's `sorryAx` in a type, which is no hole: a challenge declines it,
-- with `--allow-axioms` too.
public import SxA
public section
set_option genCtorIdx false in
inductive One : Prop where
  | mk : One
@[expose] def K (_ : Prop) : Prop := One
theorem st : K (sorryAx Prop Bool.false) := One.mk
end

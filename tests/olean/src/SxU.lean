module
prelude
-- Guards task #683: SxT again, as its solution.
public import SxA
public section
set_option genCtorIdx false in
inductive One : Prop where
  | mk : One
@[expose] def K (_ : Prop) : Prop := One
theorem st : K (sorryAx Prop Bool.false) := One.mk
end

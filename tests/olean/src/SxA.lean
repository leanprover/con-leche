module
prelude
-- Guards task #683: a home of `sorryAx`, for SxB.
public section
set_option genCtorIdx false in
inductive Bool : Type where
  | false : Bool
  | true : Bool
axiom sorryAx (α : Sort u) (synthetic : Bool) : α
end

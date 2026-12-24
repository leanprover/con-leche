module
prelude
-- Guards task #683: SxA without its `sorryAx`; its files as SxA's leave SxB's use of the name
-- undeclared.
public section
set_option genCtorIdx false in
inductive Bool : Type where
  | false : Bool
  | true : Bool
end

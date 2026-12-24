module
prelude
-- Guards task #683: a use of SxA's `sorryAx`: declined, accepted with `--allow-axioms`; with SxN's
-- files as SxA's, an unknown constant.
public import SxA
public section
theorem sx (p : Prop) (h : p) : p := sorryAx p Bool.false
end

module

public section

/-- A string literal: `tests/olean.sh` patches its bytes `61 62 63` to `61 62 ff`, which are
not UTF-8. -/
def slAbc : String := "abc"

end

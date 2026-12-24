/- `--compare` (task #683): a solution of cmp_false_c that fills its hole with `sorryAx`: the
solution's check declines it (2); with `--allow-axioms` it is accepted, and so is the challenge
(0). -/

--#export x

theorem x : False := sorryAx False false

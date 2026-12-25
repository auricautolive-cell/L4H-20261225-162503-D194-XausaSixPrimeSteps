import Target
import XausaChain
import XausaTerminal
import Certified1
import Certified2
import Certified3
import Certified4
import Certified5
import Certified6
import Mathlib.Tactic.IntervalCases

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro j hj
    interval_cases j
    · exact XausaChain.exactStep1 XausaPrime.iterate1
    · exact XausaChain.exactStep2 XausaPrime.iterate2
    · exact XausaChain.exactStep3 XausaPrime.iterate3
    · exact XausaChain.exactStep4 XausaPrime.iterate4
    · exact XausaChain.exactStep5 XausaPrime.iterate5
    · exact XausaChain.exactStep6 XausaPrime.iterate6
  · exact XausaSix.terminal_test_fails

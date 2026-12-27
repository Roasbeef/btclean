import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Turning

/-!
# The end of the message in the hash function for an outpoint on x86-64

Checked claims:

* `hashNine`, `hashTen`: the rounds for the last word.
* `hashEleven`, `hashTwelve`, `hashThirteen`: rounds after the message.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Known StateIn)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word}
  {o : OutPoint} {s : SipHash.State} {d : Word}

set_option maxRecDepth 65536 in
/-- The first round for the last word. -/
theorem hashNine (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 541#64 [8, 0, 6, 9] s [(7, d)] t) :
    Leads p lib t (Turning p fs r m 600#64 [1, 2, 0, 6] (s.before d).round
      [(7, d)]) := by
  hash_turn 600 with ⟨u7, -⟩

set_option maxRecDepth 65536 in
/-- The second round for the last word. -/
theorem hashTen (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 600#64 [1, 2, 0, 6] s [(7, d)] t) :
    Leads p lib t (Turning p fs r m 651#64 [7, 2, 0, 6] (s.round.behind d)
      []) := by
  hash_turn 651 with ⟨u7, -⟩

/-- The machine code changes the lowest byte of a register. -/
private theorem close_byte (x : Word) :
    blend 8 x (BitVec.setWidth 8 x ^^^ 255#8) = x ^^^ 255#64 := by
  rw [blend, ite_eq_right (by decide)]
  ext i lt
  have mask : (255#64).getLsbD i = decide (i < 8) := by
    revert i
    decide
  have high : (~~~BitVec.setWidth 64 (BitVec.allOnes 8)).getLsbD i = !decide (i < 8) := by
    revert i
    decide
  by_cases low : i < 8 <;> simp_all

set_option maxRecDepth 65536 in
/-- The first round after the message. -/
theorem hashEleven (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 651#64 [7, 2, 0, 6] s [] t) :
    Leads p lib t (Turning p fs r m 706#64 [6, 2, 1, 0] s.close.round
      []) := by
  hash_turn 706 with -
  all_goals simp only [close_byte]

set_option maxRecDepth 65536 in
/-- The second round after the message. -/
theorem hashTwelve (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 706#64 [6, 2, 1, 0] s [] t) :
    Leads p lib t (Turning p fs r m 754#64 [6, 2, 1, 0] s.round
      []) := by
  hash_turn 754 with -

set_option maxRecDepth 65536 in
/-- The third round after the message. -/
theorem hashThirteen (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 754#64 [6, 2, 1, 0] s [] t) :
    Leads p lib t (Turning p fs r m 802#64 [6, 2, 1, 0] s.round
      []) := by
  hash_turn 802 with -

end BtcLean.Impl.ISA.X86.Chain

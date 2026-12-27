import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordFour
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Turning

/-!
# The last two words of the hash in the hash function for an outpoint on x86-64

Checked claims:

* `hashFive`, `hashSix`: the rounds for the third word.
* `hashSeven`, `hashEight`: the rounds for the fourth word.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Known StateIn lastWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word}
  {o : OutPoint} {s : SipHash.State} {d e : Word}

set_option maxRecDepth 65536 in
/-- The first round for the third word. The fourth one comes in. -/
theorem hashFive (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 301#64 [9, 2, 6, 0] s [(7, r 2), (8, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 356#64 [9, 2, 6, 0] (s.before d).round
      [(7, readLE m (r 2 + 24#64) 8), (8, d), (1, r 1)]) := by
  hash_turn 356 with ⟨u7, u8, u1, -⟩

set_option maxRecDepth 65536 in
/-- The second round for the third word. -/
theorem hashSix (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 356#64 [9, 2, 6, 0] s [(7, e), (8, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 416#64 [9, 0, 6, 10] ((s.round.behind d).before e)
      [(7, e), (1, r 1)]) := by
  hash_turn 416 with ⟨u7, u8, u1, -⟩

set_option maxRecDepth 65536 in
/-- The first round for the fourth word. -/
theorem hashSeven (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 416#64 [9, 0, 6, 10] s [(7, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 469#64 [8, 0, 2, 6] s.round
      [(7, d), (1, r 1)]) := by
  hash_turn 469 with ⟨u7, u1, -⟩

set_option maxRecDepth 65536 in
/-- The second round for the fourth word. The last word comes in. -/
theorem hashEight (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 469#64 [8, 0, 2, 6] s [(7, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 541#64 [8, 0, 6, 9] (s.round.behind d)
      [(7, lastWord o)]) := by
  hash_turn 541 with ⟨u7, u1, -⟩
  rw [vout]
  rfl

end BtcLean.Impl.ISA.X86.Chain

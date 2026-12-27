import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Turning

/-!
# The first two words of the hash function for an outpoint on x86-64

Checked claims:

* `hashTwo`: the second round. The next word of the message comes in.
* `hashThree`, `hashFour`: the rounds for the second word.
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
/-- The second round. The next word of the message comes in. -/
theorem hashTwo (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 140#64 [9, 2, 6, 0] s [(7, r 2), (8, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 195#64 [9, 2, 6, 0] (s.round.behind d)
      [(7, r 2), (8, readLE m (r 2 + 8#64) 8), (1, r 1)]) := by
  hash_turn 195 with ⟨u7, u8, u1, -⟩

set_option maxRecDepth 65536 in
/-- The first round for the second word. -/
theorem hashThree (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 195#64 [9, 2, 6, 0] s [(7, r 2), (8, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 246#64 [9, 2, 6, 0] (s.before d).round
      [(7, r 2), (8, d), (1, r 1)]) := by
  hash_turn 246 with ⟨u7, u8, u1, -⟩

set_option maxRecDepth 65536 in
/-- The second round for the second word. The third one comes in. -/
theorem hashFour (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 246#64 [9, 2, 6, 0] s [(7, r 2), (8, d), (1, r 1)] t) :
    Leads p lib t (Turning p fs r m 301#64 [9, 2, 6, 0] (s.round.behind d)
      [(7, r 2), (8, readLE m (r 2 + 16#64) 8), (1, r 1)]) := by
  hash_turn 301 with ⟨u7, u8, u1, -⟩

end BtcLean.Impl.ISA.X86.Chain

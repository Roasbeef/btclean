import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.Saved

/-!
# The two coinbase tests in the loop of `ConnectBlock`

The function tests twice whether a transaction is a coinbase. The compiler has put the search for a
nonzero byte in the hash of the first input into the function both times.

Checked claims:

* `runScan`: a round of the first search.
* `runScanAgain`: a round of the second search.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b : Word} {heap : Memory}

/-- The registers that the search leaves alone. -/
abbrev scanKept : List Nat :=
  [2, 3, 4, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option hygiene false in
/-- One round of the search. The arguments are the offsets of the round, of the code after a nonzero
byte and of the code after the last round. -/
local macro "null_round " next:num out:num stop:num : tactic => `(tactic|
  (have code' := connectScans_loaded (code .connectBlock)
   have ends := connectFound_loaded (code .connectBlock)
   have at' (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
       b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
   have before (j : Nat) (small : j < 4) :
       b + 32#64 ≠ b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
     intro eq
     have := (BitVec.add_right_inj b).mp eq
     rw [← BitVec.ofNat_add] at this
     have := congrArg BitVec.toNat this
     rw [toNat_small (by omega), toNat_small (by omega)] at this
     omega
   have found (j : Nat) (small : j < 4) (q : Nat → Word) (same : Keeps scanKept q w)
       (other : readLE heap (b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)) 1 ≠ 0#64) :
       ScanRound (coreRV64ConnectBlockBase + $next)
         (fun t => t.pc = coreRV64ConnectBlockBase + $out)
         (coreRV64ConnectBlockBase + $stop) b 15 scanKept i w heap
         ⟨coreRV64ConnectBlockBase + $out, q, heap⟩ :=
     ⟨rfl, same, .inl ⟨rfl, 4 * i + j, by omega, by rwa [← at']⟩⟩
   rv_run code' $out
   refine leads_branch (fun zero => ?_) fun other => ?_
   · rv_run code' $out
     refine leads_branch (fun one => ?_) fun other => ?_
     · rv_run code' $out
       refine leads_branch (fun two => ?_) fun other => ?_
       · rv_run code' $out
         refine leads_branch (fun three => ?_) fun other => ?_
         · rv_run code' $out $stop $next
           refine .done ⟨rfl, by dsimp only; rv_keeps, .inr ⟨fun j small => ?_, ?_, ?_⟩⟩
           · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
             rcases this with rfl | rfl | rfl | rfl
             · exact zero
             · rwa [← at']
             · rwa [← at']
             · rwa [← at']
           · dsimp only
             rv_fact
           · dsimp only
             by_cases last : i = 7
             · subst last
               rw [ite_eq_left (by rw [← BitVec.ofNat_add]), ite_eq_left rfl]
               rfl
             · rw [ite_eq_right last, ite_eq_right fun eq => last (by
                 have := (BitVec.add_right_inj b).mp eq
                 rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add] at this
                 have := congrArg BitVec.toNat this
                 rw [toNat_small (by omega), toNat_small (by omega)] at this
                 omega)]
               rfl
         · rv_run ends
           rv_run code' $out
           rw [ite_eq_right (before 3 (by decide))]
           exact .done (found 3 (by decide) _ (by rv_keeps) other)
       · rv_run ends
         rv_run code' $out
         rw [ite_eq_right (before 2 (by decide))]
         exact .done (found 2 (by decide) _ (by rv_keeps) other)
     · rv_run ends
       rv_run code' $out
       rw [ite_eq_right (before 1 (by decide))]
       exact .done (found 1 (by decide) _ (by rv_keeps) other)
   · rv_run code' $out
     rw [ite_eq_right (by simpa using before 0 (by decide))]
     exact .done (found 0 (by decide) _ (by rv_keeps) (by simpa using other))))

set_option maxRecDepth 65536 in
/-- One round of the search before the check of the inputs. -/
theorem runScan (code : Linked p CoreConnectRV64.image heap) (shown : Shown p.readable 8 (b, 104))
    (i : Nat) (lt : i < 8) (w : Nat → Word) (end_ : w 13 = b + 32#64)
    (at_ : w 15 = b + BitVec.ofNat 64 (4 * i)) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4534#64, w, heap⟩
      (ScanRound (coreRV64ConnectBlockBase + 4534#64)
        (fun t => t.pc = coreRV64ConnectBlockBase + 1856#64)
        (coreRV64ConnectBlockBase + 4544#64) b 15 scanKept i w heap) := by
  null_round 4534 1856 4544

set_option maxRecDepth 65536 in
/-- One round of the search before the check of the scripts. -/
theorem runScanAgain (code : Linked p CoreConnectRV64.image heap)
    (shown : Shown p.readable 8 (b, 104)) (i : Nat) (lt : i < 8) (w : Nat → Word)
    (end_ : w 13 = b + 32#64) (at_ : w 15 = b + BitVec.ofNat 64 (4 * i)) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4594#64, w, heap⟩
      (ScanRound (coreRV64ConnectBlockBase + 4594#64)
        (fun t => t.pc = coreRV64ConnectBlockBase + 2340#64)
        (coreRV64ConnectBlockBase + 4604#64) b 15 scanKept i w heap) := by
  null_round 4594 2340 4604

end BtcLean.Impl.ISA.RV64.Chain

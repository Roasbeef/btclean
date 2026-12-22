import BtcLean.Impl.ISA.RV64.EngineWitnessEqualVerified

/-!
  # The RV64 EQUALVERIFY caller frame

  The comparison and HASH160 share the same upper caller frame.
  The dispatch return link itself lies below the upper frame and
  requires separate preservation.

  Checked claims:
  * All upper frame reads and engine words outside the stack
    depth survive the comparison and its services.
  * Both saved return links are unchanged.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {y : State}

variable {stringScratch boxScratch : Memory}

variable {result final : State}


/-- The comparison changes the main depth, a temporary Boolean slot,
private runtime outputs and lower frame contents. -/
theorem VerifiedEqual.higher
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch) :
    HashKept v.mem y.mem := by
  obtain ⟨t, ready, stores⟩ := done.test.placed.path
  have room {j n : Nat} (hj : j ≤ 6) (lo : (window 2).toNat ≤ (window j).toNat)
      (small : n ≤ 0x10000) : Allocated permissions (prior 2) old (window j) n :=
    Before.allocate (fun _ held => lt_of_lt_of_le held lo) hj small
  intro x n held frame depth
  have higher {p : Word} {k : Nat}
      (fit : p.toNat - 0x7000 + k ≤ hashScratch)
      (same : (0x7000 : Word) + BitVec.ofNat 64 (p.toNat - 0x7000) = p) :
      DisjointRead p k x n := same ▸ frame.storeField (p.toNat - 0x7000) k fit
  refine (done.result.read (higher (by decide) rfl) (higher (by decide) rfl)
    (higher (by decide) rfl) ((room (by decide) (by decide) (by decide)).apart held)
    ((room (by decide) (by decide) (by decide)).apart held)).trans ?_
  refine (done.test.bit.read (higher (by decide) rfl) depth).trans ?_
  have array := (room (j := 2) (n := 72) (by decide) (by decide) (by decide)).apart held
  refine (stores.read depth (array.storeField 48 24 (by decide))).trans ?_
  exact (ready.frame x n ((room (by decide) (by decide) (by decide)).apart held)).trans
    (done.test.placed.seen.read (higher (by decide) rfl) depth)

/-- The dispatcher and executeOpcode reload their original links.
The first word is handled separately from the other caller slots. -/
theorem VerifiedEqual.linksFrom {init : Nat → Word}
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCallFrom m init sig h signature key w v) :
    readLE y.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE y.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  refine ⟨(done.result.read ?_ ?_ ?_ ?_ ?_).trans ((done.test.bit.read ?_ ?_).trans
    (done.test.placed.saved.2.2.2.trans entry.2.2.links.1)),
    (done.higher.read _ _ (by decide) (by decide) (by decide)).trans entry.2.2.links.2⟩
  all_goals apply separate <;> decide

/-- The clear-flags path preserves the two outer return links. -/
theorem VerifiedEqual.links
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCall m i sig h signature key w v) :
    readLE y.mem (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE y.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 :=
  VerifiedEqual.linksFrom done call

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

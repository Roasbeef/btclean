import BtcLean.Impl.ISA.DigestEqual
import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashPushed
import BtcLean.Impl.ISA.RV64.ExecuteEqualStep

/-!
  # The two live hash operands at the RV64 OP_EQUALVERIFY call

  Checked claims:
  * The ordinal update and the next opcode dispatch preserve all
    four headers, the original scripts and the digest allocation.
  * The two top items agree byte for byte precisely when the key
    hashes to the script's twenty-byte commitment.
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

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- The third slot points to the computed digest, the fourth to
the script's 20-byte slice. All four items retain their contents. -/
def HashOperands (m heap : Memory) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashItems m heap sig signature key ∧
  SliceAt heap (StackPush.slot (window 2) 3) 0x9003 20 22 ∧
  (∀ j (hj : j < h.length), heap (0x9003 + word j) = h[j].toBitVec) ∧
  ((∀ j : Nat, j < 20 → heap (window 4 + word j) = heap (0x9003 + word j)) ↔
    Hash160.hash160 key.data = h)

/-- The live checked read, the charge and the call spills miss the
allocated digest, even though it lies outside the original scripts. -/
theorem DigestAt.enterEqual (held : DigestAt u.mem key)
    (entry : AtEqualVerify permissions live m old (window 0) (window 2)
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 u v) :
    DigestAt v.mem key := by
  obtain ⟨⟨_, path, _, mem⟩, _⟩ := entry
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  have effects := post.2.2.2.2.2.2.2.2.2.2
  intro j hj
  have bound := hj.trans_le (Hash160.hash160_length _).le
  have outside {x : Word} {n : Nat} (lo : x.toNat + n ≤ (window 4).toNat) :
      DisjointRead x n (window 4 + word j) 1 :=
    (separate (lo.trans (by decide)) (by decide : (window 4).toNat + 20 ≤ 2 ^ 64)
      (.inl lo)).field j 1 bound
  have same : readLE v.mem (window 4 + word j) 1 = readLE u.mem (window 4 + word j) 1 := by
    rw [mem]
    exact (hashMemory_read (outside (by decide)) (outside (by decide)) _ _).trans
      (effects.keep (outside (by decide)) (outside (by decide)) (outside (by decide)))
  rw [readByte, readByte] at same
  refine Eq.trans ?_ (held j hj)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- All four items survive the checked ordinal store and the
subsequent dispatch, with the bytewise comparison tied to HASH160. -/
theorem PushedHash.operands (pushed : PushedHash m i sig h signature key z w)
    (stored : u.mem = storeLE 8 w.mem (window 0 + 160) 3)
    (entry : AtEqualVerify permissions live m old (window 0) (window 2)
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h) 23 25 4 3 2 u v)
    (size : h.length = 20) :
    HashOperands m v.mem sig h signature key := by
  obtain ⟨_, _, items, top, _⟩ := pushed
  have frame := entry.2.2
  have digest : DigestAt u.mem key := by rw [stored]; exact items.digest.advance _
  have sep : DisjointRead (window 0) 440 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  have prior : PriorSlots (window 2) 4 w.mem v.mem := by
    intro i hi off bound
    refine (frame.previous i (by omega) off bound).trans ?_
    rw [stored]
    exact priorSlots_index sep (by decide : 4 ≤ 1003) _ _ i hi off bound
  have head := items.keep frame.kept
    (fun i hi => prior i (by omega)) (digest.enterEqual entry)
  have last := top.keep prior (by decide) frame.kept
  have slot := last.1
  change SliceAt _ _ _ (word h.length) _ at slot
  rw [size] at slot
  exact ⟨head, slot, last.2.1, DigestEqual.agrees size head.digest last.2.1⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

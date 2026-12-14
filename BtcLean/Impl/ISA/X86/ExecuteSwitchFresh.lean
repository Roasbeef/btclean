import BtcLean.Impl.ISA.X86.ExecuteSwitchCopy

/-!
  # The locking script's initial tokenizer

  Checked claims:
  * The temporary copy installs the exact second slice at the receiver.
  * The cursor is zero and the signed ordinal starts at minus one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}


private theorem copiedHigh (src dst : Memory) (a b : Word) :
    readLE (storeLE 8 dst a (readLE src b 8)) (a + 4) 4 = readLE src (b + 4) 4 := by
  have addr (i : Nat) : a + 4 + BitVec.ofNat 64 i - a = 4 + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.add_assoc]

private theorem copiedLow (src dst : Memory) (a b : Word) :
    (readLE (storeLE 8 dst a (readLE src b 8)) a 4).truncate 32 =
      (readLE src b 4).truncate 32 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

set_option maxHeartbeats 1500000 in
-- The two partial fields cross the copy of eleven machine words.
/-- The temporary clear, field stores and vector copies establish the
locking script's full initial tokenizer assertion. -/
theorem fresh_lockCopy (m : Memory) (sp vm data len cap : Word) :
    Fresh (lockCopy (initScratch (clearScratch m sp) sp data len cap) sp vm)
      (vm + 176) data len cap := by
  unfold Fresh lockCopy initScratch clearScratch
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, DisjointRead.read_field,
    Scan.read_eight, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, true_and]
  refine ⟨?_, ?_, trivial⟩
  · rw [show vm + 204#64 = vm + 200#64 + 4 by rw [BitVec.add_assoc]; rfl]
    rw [copiedHigh, BitVec.add_assoc]
    simp (disch := decide) only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
    rw [show sp + 260#64 = sp + 256#64 + 4 by rw [BitVec.add_assoc]; rfl]
    exact Scan.high_zero ..
  · rw [copiedLow, Btcd.RiscV.readLE_store32]
    rfl

end BtcLean.Impl.ISA.X86.Execute

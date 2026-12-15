import BtcLean.Impl.ISA.X86.EngineWitnessCloneReturn

/-!
  # Saved signing fields across the copy

  Checked claims:
  * Caller slots and all bytes of the filtered program survive
    the same ordered stores and four independent allocator frames.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The live signing locals remain above all writes, including the
saved transaction pointer at the low end of the signing frame. -/
theorem CloneRequest.slots (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (frame : CloneFrame b.mem heap) : CloneSlots ptr code.length i method heap := by
  have get (x : Word) (w : Nat) (lo : cloneSP.toNat + 256 ≤ x.toNat)
      (hi : x.toNat + w ≤ 0x4070000) : readLE heap x w = readLE a.mem x w := by
    have safe : DisjointRead cloneSP 256 x w :=
      separate (by decide) (by omega) (.inl lo)
    have link : DisjointRead cloneSP 8 x w := by simpa using safe.storeField 0 8 (by decide)
    rw [frame _ _ ((readable hi).mono (fun _ h => h.2))
        (separate (by decide) (by omega) (.inl (le_trans (by decide) lo))),
      start.mem, link.read_store]
    erw [(safe.storeField 64 8 (by decide)).read_store, cloneInitial_frame _ _ safe]
  unfold CloneSlots
  simp (disch := decide) only [get]
  exact entry.slots

/-- The program survives whether its earlier deletion kept the input
slice or returned the four-byte copy in the allocated buffer. -/
theorem CloneRequest.program (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (frame : CloneFrame b.mem heap) (lo : 0x9000 ≤ ptr.toNat)
    (hi : ptr.toNat + code.length ≤ 0x4070000) (k : Nat) (hk : k < code.length) :
    heap (ptr + word k) = code[k].toBitVec := by
  have width : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have plus : (ptr + word k).toNat = ptr.toNat + (word k).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have eq := start.original frame (x := ptr + word k) (w := 1) (by omega) (by omega)
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at eq
  have same : heap (ptr + word k) = a.mem (ptr + word k) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact same.trans (entry.program k hk)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

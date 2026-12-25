import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CheckSigStorage

/-!
  # A script object in memory on x86-64

  VerifyScript and the two script tests only read the scripts. This module
  names the object and its bytes together.

  Checked claims:
  * Changes outside the object and its bytes keep the script.
  * The bytes can be read one by one.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- A script object with its bytes at `data`. The bound on the length is that
of EvalScript, unless the caller names another one. -/
structure ScriptAt (p : Permissions) (m : Memory) (obj data : Word) (code : List UInt8)
    (limit : Nat := 10000) : Prop where
  /-- The object. -/
  object : Core.Storage m obj data code.length
  /-- It can be read. -/
  objectRead : UserSpan p.readable obj 32
  /-- The bytes can be read. -/
  read : UserSpan p.readable data code.length
  /-- The bytes. -/
  bytes : ShaReply.argument m data (word code.length) = code
  /-- There are not too many. -/
  small : code.length ≤ limit

variable {p : Permissions} {m heap : Memory} {obj data : Word} {code : List UInt8}
  {rs : List (Word × Nat)} {limit : Nat}

/-- Changes elsewhere keep the script. -/
theorem ScriptAt.keep (h : ScriptAt p m obj data code limit) (same : Changes rs m heap)
    (clear : ∀ r ∈ rs, Apart r (obj, 32)) (away : ∀ r ∈ rs, Apart r (data, code.length))
    (bound : limit < 2 ^ 64 := by decide) : ScriptAt p heap obj data code limit := by
  have gap : Clear rs obj 32 := Clear.apart (r := (obj, 32)) clear
  have size := same.read (gap.field 28 4 (by decide))
  have first := same.read (a := obj) (n := 8) (by simpa using gap.field 0 8 (by decide))
  refine ⟨?_, h.objectRead, h.read, ?_, h.small⟩
  · have old := h.object
    unfold Core.Storage at old ⊢
    rw [show obj + 28 = obj + BitVec.ofNat 64 28 from rfl, size, first]
    exact old
  · exact (slice_congr (by have := h.small; omega) fun i lt =>
      same _ (outside_iff.mpr fun r mem hit => away r mem _ hit (hits_offset lt))).trans h.bytes

/-- One byte of the script. -/
theorem ScriptAt.byte (h : ScriptAt p m obj data code limit) (i : Nat) (lt : i < code.length) :
    readLE m (data + word i) 1 = (code[i].toBitVec).zeroExtend 64 := by
  rw [Btcd.RiscV.readByte, slice_byte h.bytes lt]

/-- The first byte of the script. -/
theorem ScriptAt.head (h : ScriptAt p m obj data code limit) (lt : 0 < code.length) :
    readLE m data 1 = (code[0].toBitVec).zeroExtend 64 := by
  simpa [word] using h.byte 0 lt

/-- Changes to the first slots of a frame are changes of the frame. -/
theorem frameSlots {sp : Word} {k n : Nat} (keep : Changes (StackBlock.spots sp [(0#64, k)]) m heap)
    (le : k ≤ n) : Changes [(sp, n)] m heap := by
  refine keep.parts fun r mem => ⟨(sp, n), List.mem_singleton_self _, ?_⟩
  obtain rfl : r = (sp + 0#64, k) := List.mem_singleton.mp mem
  rw [BitVec.add_zero]
  exact .head le

/-- A range apart from the frame has its old value. -/
theorem frameKeeps {sp a : Word} {n k : Nat} (keep : Changes [(sp, n)] m heap)
    (away : Apart (sp, n) (a, k)) : readLE heap a k = readLE m a k :=
  keep.read (Clear.apart (r := (a, k)) fun _ mem => List.mem_singleton.mp mem ▸ away)

/-- The script is kept as well. -/
theorem ScriptAt.frame (h : ScriptAt p m obj data code) {sp : Word} {n : Nat}
    (keep : Changes [(sp, n)] m heap) (apart : Apart (sp, n) (obj, 32))
    (clear : Apart (sp, n) (data, code.length)) : ScriptAt p heap obj data code :=
  h.keep keep (fun _ mem => List.mem_singleton.mp mem ▸ apart) fun _ mem =>
    List.mem_singleton.mp mem ▸ clear

end BtcLean.Impl.ISA.X86.ScriptHash

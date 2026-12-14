import BtcLean.Impl.ISA.RV64.EvalPayloadAppend

/-!
  # The two occupied RV64 stack slots after relocation

  The first payload stays at its original address even when its
  three header words move. The second has independent storage.
  Its temporary reader vector keeps its own capacity.

  Checked claims:
  * The published array is full at two entries, each with the exact
    payload and capacity.
  * The reader has the second payload and its previous capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- The main stack now has two occupied slots. The new array owns
the old payload through its first header and a separate copy of the
second payload through its second header. The reader remains intact. -/
def Pair (m : Memory) (stack sp dest ptr array addr : Word)
    (cap : Nat) (bytes data : List UInt8) : Prop :=
  Output.Header m stack array (array + 48) (array + 48) ∧
  Output.Holds m array ptr (ptr + word bytes.length) bytes ∧
  Output.Holds m (array + 24) addr (addr + word data.length) data ∧
  Output.Holds m (sp + 312) dest (dest + word cap) data

private theorem keepByte {i : Nat}
    (copy : Eval.Copy.Kept live sp a m heap)
    (span : Span live ptr n) (low : DisjointRead (sp + -112) 112 ptr n)
    (stack : DisjointRead a 24 ptr n) (hi : i < n) :
    heap (ptr + word i) = m (ptr + word i) := by
  have fits : i + 1 ≤ n := hi
  have same := copy _ _ (span.field i 1 fits) (low.field i 1 fits) (stack.field i 1 fits)
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The previous header has moved to index zero. Its original bytes
and the reader's occupied prefix survive all writes, including the
release of the 24-byte header that previously pointed at them. -/
theorem pair
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (site : NextCopy base sp stop cursor dest fresh cap r item t.mem u)
    (room : item.data.length ≤ cap)
    (data : Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length)
    (reader : Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 dest cap)
    (first : Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes)
    (grown : StackCopy.Grown (appending live ptr dest bytes.length cap) u.regs (sp + -112)
      fresh array addr 1 u.mem item.data v) :
    Pair v.mem (r 10) sp dest ptr array addr cap bytes item.data ∧
    Eval.Copy.Kept live sp (r 10) u.mem v.mem := by
  obtain ⟨_, _, _, dst, _, src, _, _, _, _, _, payload, _⟩ := site
  obtain ⟨_, _, stack, second, move, keep⟩ := grown
  rw [dst] at stack keep
  rw [src] at payload
  have old : Eval.Copy.Kept live sp (r 10) u.mem v.mem :=
    fun _ _ h => keep _ _ (appendPrior _ _ _ _ h)
  have slot := Eval.Copy.slot old copy.reserved
  have same := move 0 (by decide)
  rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at same
  have gap := copy.copy.frame
  have outer : Span live (r 10) 24 := copy.copy.stackVec.1
  refine ⟨⟨stack, ⟨same _ _ _ first.1, ?_⟩, second, payload.1.after ?_, ?_⟩, old⟩
  · intro i hi
    have head : Span (appending live ptr dest bytes.length cap) ptr bytes.length :=
      (bufferLive data).mono (fun _ h => .inl h)
    exact (keepByte keep head (data.apart gap).flip (data.apart outer).flip hi).trans
      (first.2 i hi)
  · intro i hi
    rw [BitVec.add_assoc]
    apply slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (312 + i % 2 ^ 64) % 2 ^ 64 + 8 ≤ 1744
    omega
  · intro i hi
    exact (keepByte keep (bufferLive reader)
      (reader.apart (gap.mono fun _ h => .inl h)).flip
      (reader.apart (outer.mono fun _ h => .inl h)).flip (hi.trans_le room)).trans
      (payload.2 i hi)

end BtcLean.Impl.ISA.RV64.Eval.Payload

import BtcLean.Impl.ISA.RV64.SegwitArgs
import BtcLean.Impl.ISA.RV64.SegwitOutput
import BtcLean.Impl.ISA.RV64.SegwitRequests
import BtcLean.Impl.ISA.RV64.SegwitStage
import BtcLean.Impl.ISA.RV64.WireCalls

/-!
  # The surroundings of the btcd BIP143 serializer on RV64

  The serializer runs linked code, asks the runtime for objects and reads the
  transaction, the cached hashes and the script code. None of these inputs
  changes while it runs.

  Checked claims:
  * The first input field of every step can be read from the memory at the
    start of the call.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend (TxRead.Spans TxRead.Aligned TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code, the services and the inputs of one run of the serializer. -/
structure Env (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee : Nat) (v : Args) (raw : List UInt8) (i : Nat) : Prop where
  /-- The serializer. -/
  code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc)
  /-- The trampoline to the allocator. -/
  jump : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- The allocator. -/
  object : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- The method Write of the digest. -/
  append : Linked p I start (btcdRV64ShaWriteBase, btcdRV64ShaWrite)
  /-- The function WriteVarBytes. -/
  varBytes : Linked p I start (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes)
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I start (k.base, k.image)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- The wire writers serve their calls. -/
  wire : WireCalls p lib H e fee
  /-- The stack has room for the callees, also below DoubleHashRaw and the
  closure for one output. -/
  nested : e + 144 ≤ depth
  /-- The code of DoubleHashRaw. -/
  driver : ∀ t ∈ HashDriver.texts, Linked p I start t
  /-- Its constants. -/
  tables : ∀ t ∈ HashDriver.constants, Constant p I start t
  /-- The code of the closure for one output. -/
  output : ∀ t ∈ SegwitOutput.texts, Linked p I start t
  /-- The transaction. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ I x) start v.tx
  /-- Its locking scripts leave room for a length prefix. -/
  short : ∀ j < TxRead.count start (v.tx + 32),
    TxRead.count start (TxRead.entry start (v.tx + 32) j + 8) < 2 ^ 60
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned start v.tx
  /-- The index names an input. -/
  index : v.index = word i ∧ i < TxRead.count start (v.tx + 8)
  /-- The cached hashes. -/
  hashes : Span p.readable v.hashes 96 ∧ Span I v.hashes 96
  /-- The script code. -/
  script : Span p.readable v.script raw.length ∧ Span I v.script raw.length
  /-- The length of the script code. -/
  size : v.size = word raw.length ∧ raw.length ≤ v.cap.toNat ∧ raw.length < 2 ^ 59
  /-- The bytes of the script code. -/
  bytes : ShaReply.argument start v.script (word raw.length) = raw

/-- The fields that stay in the frame from the first write to the last. -/
def base (link tab d o z : Word) (v : Args) : Fields :=
  (184, 8, o) :: (176, 8, z) :: saved link tab d v

/-- The hash type as the frame holds it. -/
def typeWord (v : Args) : Word := v.hashType.toBitVec.zeroExtend 64

/-- A listed field is a known field. -/
macro (name := fieldMem) "field_mem" : tactic =>
  `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

/-- The record of the signed input. -/
def row (start : Memory) (v : Args) (i : Nat) : Word := TxRead.entry start (v.tx + 8) i

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

namespace Env

/-- The stack has room for a direct callee. -/
theorem deep (env : Env p lib H depth I start e fee v raw i) : e ≤ depth := by
  have := env.nested
  omega

/-- A word of the transaction header. -/
theorem header (env : Env p lib H depth I start e fee v raw i) (off k : Nat) (fits : off + k ≤ 64)
    (even : k = 4 ∨ k = 8) (at_ : off % k = 0) : DataAccess p.readable (v.tx + word off) k ∧
      Span I (v.tx + word off) k := by
  have span := env.tx.header.field off k fits
  refine ⟨⟨?_, span.mono fun _ h => h.1⟩, span.mono fun _ h => h.2⟩
  have align := env.lined.header
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  rcases even with rfl | rfl <;> omega

/-- A field of the record of the signed input. -/
theorem field (env : Env p lib H depth I start e fee v raw i) (off k : Nat) (fits : off + k ≤ 96)
    (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :
    DataAccess p.readable (row start v i + word off) k ∧ Span I (row start v i + word off) k := by
  have span := (env.tx.input i env.index.2).field off k fits
  refine ⟨⟨?_, span.mono fun _ h => h.1⟩, span.mono fun _ h => h.2⟩
  have align : (row start v i).toNat % 8 = 0 := env.lined.input i env.index.2
  change ((row start v i) + word off).toNat % k = 0
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  rcases even with rfl | rfl <;> omega

end Env

/-- An input slice for a callee of the serializer. -/
theorem Stage.input (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    {src : Word} {n : Nat} (read : Span p.readable src n) (span : Span I src n) :
    Source p H ⟨sp, depth, 224⟩ s.mem src n ∧ DisjointRead d 120 src n :=
  ⟨.input h.seat.frame read span, fun i hi => h.seat.sink.apart _ (span.2 i hi)⟩

/-- The serializer asks for a new object. -/
theorem Stage.ask (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (k : GoType) {b : Word}
    (asks : CheckedArrives p s (Asks k b sp g s.mem)) (even : b &&& ~~~1 = b)
    (room : cost + H.charge k.size ≤ H.room first) (avoid : Avoid l [(8, 8)])
    (next : ∀ t q, t.regs 10 = q → Own p H sp d depth I first q k.size t.mem →
      DisjointRead q k.size z 32 → (∀ i, i < k.size → t.mem (q + word i) = 0) →
      Stage p H sp g tab d depth I start first o z b l (cost + H.charge k.size) size msg t →
      Served p lib post t) : Served p lib post s := by
  refine .block asks fun t ⟨⟨tpc, t1, t2, t27, tm⟩, t10⟩ => ?_
  refine .block (GoType.jump (r := t.regs) (m := t.mem)
    (by rw [tm]; exact env.jump.now h.seat.frame)
    env.jump.1 |> from_pc tpc) fun u ⟨upc, u1, u2, u27, u10, um⟩ => ?_
  exact h.make k env.makes env.deep env.object (env.types k) rfl
    ⟨upc, u1.trans t1, u2.trans t2, u27.trans t27, um.trans tm⟩ (u10.trans t10) even room avoid next

end BtcLean.Impl.ISA.RV64.Segwit

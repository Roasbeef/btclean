import BtcLean.Impl.ISA.SegwitModes
import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.X86.SegwitOutput
import BtcLean.Impl.ISA.X86.SegwitRequests
import BtcLean.Impl.ISA.X86.SegwitStage
import BtcLean.Impl.ISA.X86.WireRuns

/-!
  # The surroundings of the btcd BIP143 serializer on x86-64

  The serializer runs linked code, asks the runtime for objects and reads the
  transaction, the cached hashes and the script code. None of these inputs
  changes while it runs.

  Checked claims:
  * The first input field of every step can be read from the memory at the
    start of the call.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend (TxRead.Spans TxRead.Full TxRead.Aligned TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code, the services and the inputs of one run of the serializer. -/
structure Env (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee : Nat) (v : Args) (raw : List UInt8) (i : Nat) : Prop where
  /-- The serializer. -/
  code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)
  /-- The linked addresses are canonical. -/
  user : Canonical p
  /-- The allocator. -/
  object : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The method Write of the digest. -/
  append : Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite)
  /-- The function WriteVarBytes. -/
  varBytes : Linked p I start (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes)
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I start (k.base, k.image)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- Every run of a wire writer appends the bytes of its argument. -/
  wire : WireRuns p lib H e fee I start
  /-- The stack has room for the callees, also below DoubleHashRaw and the
  closure for one output. -/
  nested : e + 168 ≤ depth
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
  /-- Their capacities are sufficient. -/
  full : TxRead.Full start v.tx
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned start v.tx
  /-- The index names an input. -/
  index : v.index = word i ∧ i < TxRead.count start (v.tx + 8)
  /-- The cached hashes. -/
  hashes : Span p.readable v.hashes 96 ∧ Span I v.hashes 96
  /-- The script code. -/
  script : Span p.readable v.script raw.length ∧ Span I v.script raw.length
  /-- The length of the script code. -/
  size : v.size = word raw.length ∧ raw.length ≤ v.cap.toNat ∧ v.cap.toNat < 2 ^ 63 ∧
    raw.length < 2 ^ 59
  /-- The bytes of the script code. -/
  bytes : ShaReply.argument start v.script (word raw.length) = raw

/-- The fields that stay in the frame from the first write to the last. -/
def base (link : Word × Word) (tab d o z : Word) (v : Args) : Fields :=
  (160, 8, o) :: (152, 8, z) :: saved link tab d v

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

namespace Env

/-- The stack has room for a direct callee. -/
theorem deep (env : Env p lib H depth I start e fee v raw i) : 8 + e ≤ depth := by
  have := env.nested
  omega

/-- The stack has room for a return address. -/
theorem push (env : Env p lib H depth I start e fee v raw i) : 8 ≤ depth := by
  have := env.nested
  omega

/-- A word of the transaction header. -/
theorem header (env : Env p lib H depth I start e fee v raw i) (off k : Nat)
    (fits : off + k ≤ 64) :
    UserSpan p.readable (v.tx + word off) k ∧ Span I (v.tx + word off) k := by
  have span := env.tx.header.field off k fits
  exact ⟨env.user.read (span.mono fun _ h => h.1), span.mono fun _ h => h.2⟩

/-- A field of the record of the signed input. -/
theorem field (env : Env p lib H depth I start e fee v raw i) (off k : Nat)
    (fits : off + k ≤ 96) :
    UserSpan p.readable (row start v i + word off) k ∧ Span I (row start v i + word off) k := by
  have span := (env.tx.input i env.index.2).field off k fits
  exact ⟨env.user.read (span.mono fun _ h => h.1), span.mono fun _ h => h.2⟩

end Env

/-- An input slice for a callee of the serializer. -/
theorem Stage.input (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    {src : Word} {n : Nat} (read : Span p.readable src n) (span : Span I src n) :
    Source p H ⟨sp, depth, 208⟩ s.mem src n ∧ DisjointRead d 120 src n :=
  ⟨.input h.seat.frame read span, fun i hi => h.seat.sink.apart _ (span.2 i hi)⟩

/-- The serializer asks for a new object. -/
theorem Stage.ask (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (k : GoType) {b : Word}
    (asks : CheckedArrives p s (Asks k b sp g s.mem)) (canonical : b.toNat < 2 ^ 47)
    (room : cost + H.charge k.size ≤ H.room first) (avoid : Avoids l [(0, 8)])
    (next : ∀ t q, t.regs 0 = q → Own p H sp d depth I first q k.size t.mem →
      DisjointRead q k.size z 32 → (∀ i, i < k.size → t.mem (q + word i) = 0) →
      Stage p H sp g tab d depth I start first o z b l (cost + H.charge k.size) size msg t →
      Served p lib post t) : Served p lib post s := by
  refine .block asks fun t ⟨at_, arg⟩ => ?_
  exact h.make k env.makes env.deep env.object (env.types k) rfl at_ arg canonical room avoid next

end BtcLean.Impl.ISA.X86.Segwit

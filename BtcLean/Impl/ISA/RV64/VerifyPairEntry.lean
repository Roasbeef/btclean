import BtcLean.Impl.ISA.RV64.VerifyPairTest

/-!
  # RV64 verifier inputs for two nonempty data pushes

  The second stack insertion uses one more constant than
  the first. Its library copy is conditional on the second
  payload length. The interpreter may use either reader path.

  Checked claims:
  * Two legal push payloads fit within the script-size bound.
  * The growth constant and optional copy binding survive the
    verifier prefix and the first interpreter call.
  * The actual locking bytes exclude both template matches.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer)

set_option maxRecDepth 65536

variable {p : Permissions} {live remaining : Word → Prop} {response : State → Option State}
  {base eval bias fn move sp low guard canary data stop ptr dest array addr a : Word}
  {m : Memory} {r regs : Nat → Word} {s t u : State} {n k : Nat}
  {op next : UInt8} {token item : Script.Token} {tail rest bytes payload : List UInt8}

/-- Two pushes with legal payload lengths fit within the script
limit even with two four-byte length fields. -/
theorem pairLength (parse : Script.Token.read op tail = some (token, next :: rest))
    (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (limit : item.data.length ≤ 520) : (op :: tail).length ≤ 10000 := by
  have size {tok : Script.Token} (h : tok.data.length ≤ 520) : tok.byteSize ≤ 525 := by
    rw [Script.Token.byteSize, Script.Token.lengthFieldSize]
    split_ifs <;> omega
  rw [← (Script.Token.read_consumes parse).2.2.2,
    ← (Script.Token.read_consumes readNext).2.2.2, List.length_nil]
  have first := size bound
  have second := size limit
  omega

/-- The verifier protects the truncated reciprocal used to publish
the second stack header. The first insertion only needs the original
maximum and inverse constants. -/
def PairTables (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp err : Word) : Prop :=
  let a := bias + coreRV64VectorOverflowBase
  Heap.Image live (child sp + -112) 112 m a coreRV64VectorOverflow ∧
    DataAccess p.readable a 8 ∧ Outside sp err a coreRV64VectorOverflow.size

/-- The overflow constant and growth data survive at either
interpreter entry. -/
theorem PairTables.afterAt (tables : PairTables p live m bias sp (r 15))
    (copy : Zero p live remaining m bias sp guard canary r)
    (stack : s.regs 10 = sp + 56) (fields : Fields sp (r 15) s.regs)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.AppendTables p live s.mem (bias + coreRV64EvalScriptBase) (child sp) s.regs := by
  obtain ⟨image, access, safe⟩ := tables
  have loc := (Eval.copyTarget bias).1
  have max : bias + coreRV64StackCopyBase + 0x2f9a5a#64 = bias + coreRV64VectorMaxBase :=
    (StackCopy.addresses bias).2.1
  have addr : bias + coreRV64StackCopyBase + 0x2f6bd2#64 = bias + coreRV64VectorOverflowBase :=
    (StackCopy.releaseAddresses bias).1
  constructor
  · rw [stack, loc, max]
    exact copy.maximum.1.storeField 56 24 (by decide)
  · rw [loc, addr]
    exact ⟨image.span, image.apart, keep.mapped safe image.mapped⟩
  · rw [loc, addr]
    exact access
  · rw [loc, addr]
    exact ⟨safe.2.1, fields.outside safe⟩
  · rw [stack, loc, addr]
    exact safe.1.storeField 56 24 (by decide)

/-- The two interpreter calls use the same protected constants,
including the truncated reciprocal at the second insertion. -/
theorem PairTables.after (tables : PairTables p live m bias sp (r 15))
    (copy : Zero p live remaining m bias sp guard canary r)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.AppendTables p live s.mem (bias + coreRV64EvalScriptBase) (child sp) s.regs :=
  tables.afterAt copy call.2.2.1
    ⟨.inr call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩ keep

/-- Only a second payload longer than one byte needs the original
loader binding for memmove. The response itself belongs to the
runtime contract at the reached second insertion. -/
def PairLibrary (p : Permissions) (live : Word → Prop)
    (bias move sp err : Word) (m : Memory) (k : Nat) : Prop :=
  1 < k → Memmove.Resolved p bias move m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Outside sp err (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧ Outside sp err (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (child sp + -112) 112 (bias + coreRV64MemmoveSlot) 8

/-- The reached interpreter can use the original memmove
binding with either execution record. -/
theorem PairLibrary.afterAt (lib : PairLibrary p live bias move sp (r 15) m k)
    (stack : s.regs 10 = sp + 56) (fields : Fields sp (r 15) s.regs)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.AppendLibrary p live bias move (child sp) s.regs s.mem k := by
  intro many
  obtain ⟨⟨mapped, exec, read, value, bit⟩, code, gap, slot, safe, away⟩ := lib many
  exact ⟨⟨keep.mapped gap mapped, exec, read, (keep _ _ safe).trans value, bit⟩,
    code, slot, away, ⟨safe.2.1, fields.outside safe⟩,
    by rw [stack]; exact safe.1.storeField 56 24 (by decide)⟩

/-- The second insertion sees the original loader binding even if
the first item used only an inline copy. -/
theorem PairLibrary.after (lib : PairLibrary p live bias move sp (r 15) m k)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.AppendLibrary p live bias move (child sp) s.regs s.mem k :=
  lib.afterAt call.2.2.1
    ⟨.inr call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩ keep

/-- The interpreter calls the allocator for its initial reader and
stack, optionally replaces the reader, appends the second item and
releases the reader at its resulting capacity. -/
def PairHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (eval move sp data stop : Word) (token item : Script.Token) (s : State) : Prop :=
  let n := token.data.length
  let k := item.data.length
  Eval.Payload.Runtime p live response eval (child sp) s ∧
  Eval.Payload.Allocations p live response eval (child sp) n s ∧
  Eval.Payload.Growth p live response eval move (child sp) n k s ∧
  Eval.Payload.AppendCalls p live response eval move (child sp) stop
    (data + word token.byteSize) s.regs n item s.mem ∧
  Eval.Payload.PairCleanup p live response eval move (child sp) n k s

/-- The represented sequence of nonempty pushes cannot be a P2SH
or witness locking template, regardless of prevector layout. -/
theorem Locking.pair {tokens : List Script.Token}
    (locking : Locking p m eval sp (r 15) guard (r 11) data stop bytes)
    (object : Span live (r 11) 32) (script : Span live data bytes.length)
    (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data bytes.length)
    (read : Span p.readable data bytes.length) (seq : Spend.PushSequence bytes tokens) :
    Nonmatching p m (r 11) (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
  obtain ⟨no, miss⟩ := seq.noTemplates
  exact .inr ⟨data, stop, _, locking.storage, locking.view, locking.ptr, read,
    ⟨locking.object.templates, locking.object.clear, object, reach, locking.object⟩,
    ⟨locking.script.templates, locking.script.clear, script, apart, locking.script⟩, no, miss⟩

end BtcLean.Impl.ISA.RV64.Verify

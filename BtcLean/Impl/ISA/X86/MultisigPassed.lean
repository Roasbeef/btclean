import BtcLean.Impl.ISA.MultisigSigns
import BtcLean.Impl.ISA.Spend.MultisigPass
import BtcLean.Impl.ISA.X86.LegacyRun
import BtcLean.Impl.ISA.X86.MultisigFailed
import BtcLean.Impl.ISA.X86.MultisigHolding
import BtcLean.Impl.ISA.X86.SegwitDigest

/-!
  # The end of a pass in the walk of btcd's opcodeCheckMultiSig on x86-64

  A pass over a key ends at the head of the walk, or the opcode returns the
  error of the encoding check.

  Checked claims:
  * The inputs of the opcode are inputs of the functions that a pass calls.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Seen answerFrom)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized body count)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the signature hash over a script code of `size` bytes takes from the
heap at most. -/
def digestCost (H : GoHeap) (hashFee wireFee : Nat) (c : Call) (size : Nat) (start : Memory) :
    Nat :=
  if c.witness then SegwitHash.cost H wireFee else Legacy.charge H hashFee size start (c.vm + 8)

/-- What one pass takes from the heap at most. -/
def passCost (H : GoHeap) (fee hashFee checkFee wireFee : Nat) (c : Call) (size : Nat)
    (start : Memory) : Nat :=
  H.charge 24 + fee + (fee + (digestCost H hashFee wireFee c size start + checkFee))

/-- The walk is at its head again, and the Script rule goes on from there. -/
def Moved (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start first : Memory) (t : Taken)
    (script : List UInt8) (cost i j : Nat) (u : State) : Prop :=
  ∃ next, Head p H I sp depth c flags start first t cost next (j + 1) u ∧
    answerFrom c flags ctx script t.code i j = answerFrom c flags ctx script t.code next (j + 1)

/-- The state after one pass that started with `i` matched signatures and `j`
used keys. -/
def Passed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (ctx : SpendContext) (start first : Memory) (t : Taken)
    (script : List UInt8) (cost i j : Nat) (u : State) : Prop :=
  Moved p H I sp depth c flags ctx start first t script cost i j u ∨
    Failed p H I sp depth c start first cost u ∧
      ∃ err, answerFrom c flags ctx script t.code i j = .error err

/-- The walk is at the encoding check of the key. -/
def Asking (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost i j : Nat)
    (key sig : Item) (method : UInt8) (u : State) : Prop :=
  (Runs (here + 2893) sp c.thread u ∧ u.regs 10 = key.ptr) ∧
    Walked p H I sp depth c flags start first t cost
      (holdWords c t i j key sig (Legacy.kindOf method)) u.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp : Word} {a : StackArea}
  {depth index i j cost more k n : Nat} {c : Call} {cur : Cursor} {flags : Script.Flags}
  {ctx : SpendContext} {script : List UInt8} {start first m : Memory} {t : Taken} {x : Item}
  {s : State} {l : Segwit.Fields}

/-- A higher bound on the heap use. -/
theorem Moved.weaken (h : Moved p H I sp depth c flags ctx start first t script cost i j s)
    (le : cost ≤ more) : Moved p H I sp depth c flags ctx start first t script more i j s :=
  let ⟨next, head, same⟩ := h
  ⟨next, head.weaken le, same⟩

/-- A higher bound on the heap use. -/
theorem Passed.weaken (h : Passed p H I sp depth c flags ctx start first t script cost i j s)
    (le : cost ≤ more) : Passed p H I sp depth c flags ctx start first t script more i j s :=
  h.imp (·.weaken le) fun ⟨failed, err⟩ => ⟨failed.weaken le, err⟩

/-- The error of a callee is the error of the opcode. -/
theorem Walked.fail (h : Walked p H I sp depth c flags start first t cost l s.mem)
    (run : Runs c.back (sp + word 600) c.thread s) (bad : s.regs 0 ≠ 0) :
    Failed p H I sp depth c start first cost s :=
  ⟨run, bad, h.paused.stage.forget nofun⟩

/-- A part of the engine that the opcode does not write is an input of its
callees. -/
theorem Env.source (env : Env p I c cur index flags script start C)
    (f : GoFrame p H a c.thread I start m)
    (part : k + n ≤ 296 ∨ 304 ≤ k ∧ k + n ≤ 376 ∨ 384 ≤ k ∧ k + n ≤ 440) :
    Source p H a m (c.vm + BitVec.ofNat 64 k) n := by
  refine .input f (env.engine.field k n (by omega)) ?_
  have shift {b : Nat} (le : b ≤ k) :
      c.vm + BitVec.ofNat 64 b + BitVec.ofNat 64 (k - b) = c.vm + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
  rcases part with low | ⟨low, high⟩ | ⟨low, high⟩
  · exact env.fixed.1.field k n low
  · exact shift low ▸ env.fixed.2.1.field (k - 304) n (by omega)
  exact shift low ▸ env.fixed.2.2.field (k - 384) n (by omega)

/-- An operand is a slice of the opcode. -/
theorem item_slice (f : GoFrame p H a c.thread I start m) (at_ : x.At p I start) :
    Slice (Reads p H a m) m x.ptr (word x.bytes.length) (word x.cap) x.bytes := by
  obtain ⟨span, bytes, -, fits, small⟩ := at_
  exact ⟨rfl, by rw [word_nat (by omega)]; exact ⟨fits, small⟩,
    span.mono fun _ => seen_reads f, fun i hi => (f.same _ (span.2 i hi).2).trans (bytes i hi)⟩

/-- A signature without its hash type is a slice of the opcode. -/
theorem item_dropped (f : GoFrame p H a c.thread I start m) (at_ : x.At p I start) :
    Slice (Reads p H a m) m x.ptr (word (x.bytes.length - 1)) (word x.cap) x.bytes.dropLast := by
  obtain ⟨-, ⟨fits, small⟩, span, bytes⟩ := item_slice f at_
  have size : x.bytes.dropLast.length = x.bytes.length - 1 := List.length_dropLast
  refine ⟨by rw [size], ⟨by omega, small⟩, ⟨span.1.trans' (by omega), fun i hi =>
    span.2 i (by omega)⟩, fun i hi => ?_⟩
  rw [List.getElem_dropLast]
  exact bytes i (by omega)

/-- The transaction still has its first bytes. -/
theorem Env.tx_now (env : Env p I c cur index flags script start C)
    (f : GoFrame p H a c.thread I start m) :
    Spans (Reads p H a m) m (c.vm + 8) ∧ Sized m (c.vm + 8) ∧
      body m (c.vm + 8) = body start (c.vm + 8) ∧
      count m (c.vm + 8 + 8) = count start (c.vm + 8 + 8) ∧
      ∀ fee size, Legacy.charge H fee size m (c.vm + 8) =
        Legacy.charge H fee size start (c.vm + 8) := by
  have same : ∀ x, Seen p I x → m x = start x := fun x h => f.same x h.2
  obtain ⟨ins, -, price⟩ := Legacy.charge_kept (H := H) same env.tx
  exact ⟨(env.tx.kept same).mono fun _ => seen_reads f, env.sized.kept same env.tx,
    env.tx.body same, ins, fun fee size => by rw [Legacy.charge, Legacy.charge, price]⟩

end BtcLean.Impl.ISA.X86.Multisig

import BtcLean.Impl.ISA.X86.VerifyNullSource

/-!
  # Both backup iterations on x86-64 with a null signature

  The vector request and the key request use the original linked
  allocation sites. There is no intervening request for payload bytes.

  Checked claims:
  * The real key copy follows the checked null iteration.
  * It uses inline copy or the selected bulk service according to the actual key length.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- Two occupied inputs require just the vector and key allocations. -/
def NullBoth (key : List UInt8) (t u : State) : Prop :=
  ∃ s b v, SavedPairRequest t s ∧ Granted 1302 vector 48 s b ∧
    NullAdvanced b v ∧ Iteration true (Core.SequencePool.payload 1) key v u

/-- Clearing the null vector changes no storage outside its destination. -/
theorem NullAdvanced.kept (h : NullAdvanced b u) : Kept false b.mem u.mem :=
  fun a n _ _ other => h.writes a n other

/-- The earlier array and high verifier fields survive both the request
spills and the first iteration. -/
theorem NullAdvanced.prior (h : NullAdvanced b u)
    (spills : Heap.Preserved (occupied vector) sp 1920 m b.mem) :
    Heap.Preserved (occupied vector) sp 1920 m u.mem :=
  spills.trans fun _ _ span gap => h.kept.prior _ _ span (gap.storeField 1864 8 (by decide))

/-- A P2SH allocation request from the original scriptSig return reaches
the shared publication block with the key fully copied after the null slot. -/
theorem bothNull (h : NullStack flags key (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (pos : 0 < key.length) (last : key.length ≤ 520)
    (request : SavedPairRequest t s) : ∃ u, NullBoth key t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have start : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have grant := headers request
  let b := VerifyWitness.resume s vector
  have spills : Heap.Preserved (occupied vector) sp 1920 t.mem b.mem :=
    Heap.of_framed request.writes
  have supply := h.supply.path request.path
  have text := Eval.preserve request.path start ex
  rw [← grant.memory] at supply text
  have src := nullStack h spills
  obtain ⟨v, left⟩ := firstNull request grant src.storage.1.head.1 text ex
  have keep := left.kept.prior
  have code := keep.mapped (initial (held (by decide +kernel)))
    (separate (by decide) (by decide +kernel) (by decide)) text
  have pc : s.pc = coreAMD64OperatorNewBase := request.call.1
  have entry := request.call.2.1
  have exec := request.call.2.2.1
  rw [pc] at entry exec
  have alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew v.mem :=
    keep.mapped (initial (held (by decide +kernel)))
      (separate (by decide) (by decide +kernel) (by decide)) entry
  have endAt := (keep _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans request.bounds.1
  have next := nullStack h (left.prior spills)
  obtain ⟨readKey, inputKey, gapKey⟩ :=
    nullPayload h (buf := Core.SequencePool.payload 1) pos (by simp)
  have item := next.storage.1.tail.head
  obtain ⟨d, pendingKey⟩ := secondNull left pos last item code ex alloc exec
  obtain ⟨u, right⟩ := pendingKey.finish pos last item readKey inputKey gapKey endAt
    (supply.path left.path) code ex
  exact ⟨u, s, b, v, request, grant, left, right⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

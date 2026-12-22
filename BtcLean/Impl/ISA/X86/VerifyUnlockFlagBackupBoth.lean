import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSecond

/-!
  # Two checked iterations from the flagged scriptSig return

  The first iteration starts at the header allocation's return.
  Its increment reaches the next source at +1428. The second
  starts in that exact state and ends at the publication code.

  Checked claims:
  * Both items travel through the measured requests in source order.
  * The two allocations use distinct cursors even at equal lengths.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.TokenizerImages

variable {flags : Script.Flags} {signature key sig pk : List UInt8}
  {address : Word} {m : Memory} {empty : Bool}

/-- The two iterations share the header allocation and the checked
first comparison, with no intervening service or assumed state. -/
def Both (ptr address : Word) (signature key : List UInt8) (t u : State) : Prop :=
  ∃ s b v, SavedPairRequest t s ∧ Granted 1302 vector 48 s b ∧
    Iteration false ptr signature b v ∧ Iteration true address key v u

/-- From the enabled branch of the original caller the two
allocations and copies reach the saved stack publication block. -/
theorem both
    (h : FlagStack flags signature key ptr address (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (first : signature.length ≤ 520) (last : key.length ≤ 520)
    (request : SavedPairRequest t s) : ∃ u, Both ptr address signature key t u := by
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
  obtain ⟨c, pending⟩ := firstCall h small first request grant
  obtain ⟨read, input, gap⟩ := activePayload h (buf := ptr) (bytes := signature) (by simp)
  have src := activeStack h spills
  obtain ⟨v, left⟩ := pending.finish src.storage.2.1.head.1 first src.storage.1.head
    read input gap request.bounds.1 supply text ex
  have keep := left.done.2.prior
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
  have next := activeStack h (left.prior spills)
  obtain ⟨readKey, inputKey, gapKey⟩ := activePayload h (buf := address) (bytes := key) (by simp)
  have pos := next.storage.2.1.tail.head.1
  have item := next.storage.1.tail.head
  obtain ⟨d, pendingKey⟩ := secondCall left.done.1 pos last item code ex alloc exec
  obtain ⟨u, right⟩ := pendingKey.finish pos last item readKey inputKey gapKey endAt
    (left.supply supply) code ex
  exact ⟨u, s, b, v, request, grant, left, right⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

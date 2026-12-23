import BtcLean.Impl.ISA.RV64.EngineWitnessFlagShaReply

/-!
  # The RV64 hash return links with consensus flags

  The handler, dispatcher and Step return addresses come from
  the same checked call as the selected SHA-256 request. Preserve
  each link through the allocation and nested service frames.

  Checked claims:
  * Saving the links is independent of the key length.
  * The SHA-256 entry retains all three handler slots and the Step link.
  * The linked RIPEMD-160 wrapper can load the same handler slots.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s u back t w v a out : State}

/-- The measured call preserves the three handler words and the
Step link independently of the input length. -/
theorem ShaCall.savedLinks {h y : State}
    (atHash : EnteredHash m sig hash signature key s t v h y)
    (call : ShaCall sig signature key y u) :
    HashLinks u.mem ∧ readLE u.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  obtain ⟨link, _, _, _, caller, vm⟩ := atHash.request.saved separateHash
  have target := atHash.dispatch.call
  have preserved (a : Word) (fit : a.toNat + 8 ≤ (window 4).toNat)
      (gap : DisjointRead (hashBase old + 240) 8 a 8) :=
    atHash.call.keep (priorSpan fit) gap
  have before : HashLinks y.mem := by
    refine ⟨(preserved _ (by decide) ?_).trans (link.trans target.call.2.1),
      (preserved _ (by decide) ?_).trans (caller.trans target.links.1),
      (preserved _ (by decide) ?_).trans vm⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  constructor
  · rw [call.memory, shaStores]
    have saved : HashLinks (shaSpills y.mem (hashBase old) (y.regs 1) (y.regs 10)) := by
      simp (disch := decide) only [HashLinks, shaSpills, DisjointRead.read_field]
      exact before
    apply saved.after (shaClearBytes_framed _ _ _ le_rfl)
    all_goals exact separate (by decide) (by decide) (by decide)
  have frame : Scan.Framed y.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  refine (frame _ _ ?_).trans ((preserved _ (by decide) ?_).trans
    ((atHash.request.keep ?_ ?_).trans target.links.2))
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Both return links and the engine pointer are present above
the requested SHA-256 call. The Step link is also still readable. -/
theorem ReachedSha.links (run : ReachedSha m sig hash signature key s u) :
    HashLinks u.mem ∧ readLE u.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214 := by
  obtain ⟨_, _, _, _, atHash, call⟩ := run.path
  exact ShaCall.savedLinks atHash call

private theorem methodFrame {a b : State}
    (abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) a b) :
    Scan.Framed a.mem b.mem 0x7000 writeSize := by
  intro x n away
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega)), abi.2.2.2 _ (away n (by omega))]

/-- Given the saved handler words at SHA entry, the measured write
and sum calls preserve them through the last response. -/
theorem preservedHashLinks (links : HashLinks u.mem)
    (write : WriteAt m sig signature key u back t w)
    (done : AfterWrite m sig signature key u w v)
    (ready : SumAt m sig signature key u v a)
    (sum : AfterSum m sig signature key u a out) : HashLinks out.mem := by
  have returned := links.below write.1.1.1.effect (by decide)
  have called := returned.below write.1.2.1.effect (by decide)
  have prepared := called.below write.2.1.effect (by decide)
  have written := prepared.below (methodFrame done.abi) (by decide)
  have entered := written.below ready.1.effect (by decide)
  exact entered.below (methodFrame sum.abi) (by decide)

/-- The service replies and the checked wrapper calls preserve all
three handler slots until the RIPEMD-160 wrapper resumes. -/
theorem ReachedSha.returnLinks (run : ReachedSha m sig hash signature key s u)
    (write : WriteAt m sig signature key u back t w)
    (done : AfterWrite m sig signature key u w v)
    (ready : SumAt m sig signature key u v a)
    (sum : AfterSum m sig signature key u a out) : HashLinks out.mem := by
  exact preservedHashLinks run.links.1 write done ready sum

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

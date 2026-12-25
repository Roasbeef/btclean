import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.RV64.DeletionRunning

/-!
  # The version-zero witness program in the engine

  NewEngine finds a witness program in the output script and stores its version and
  its slice in the engine. This module does not depend on the architecture.

  Checked claims:
  * `Programmed.went`: the run of a script keeps these facts.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` has a version-zero witness program. The list of scripts has the
capacity `limit`. -/
structure Programmed (p : Permissions) (I : Word → Prop) (m : Memory) (vm data room : Word)
    (limit : Nat) (program : List UInt8) : Prop where
  /-- The capacity of the list. -/
  limit : readLE m (vm + word 144) 8 = word limit
  /-- The version. -/
  version : readLE m (vm + word 384) 8 = 0
  /-- The first byte. -/
  pointer : readLE m (vm + word 392) 8 = data
  /-- The size. -/
  size : readLE m (vm + word 400) 8 = word program.length
  /-- The capacity of the slice. -/
  room : readLE m (vm + word 408) 8 = room
  /-- The slice is not nil. -/
  some : data ≠ 0
  /-- It is short. -/
  small : program.length < 2 ^ 31
  /-- The bytes are inputs of the loop. -/
  bytes : Span (Seen p I) data program.length ∧ Stored data program m

variable {j : Job} {w w' : Turn} {m heap : Memory} {data room : Word} {cost limit : Nat}
  {program : List UInt8} {p : Permissions} {I J : Word → Prop} {vm : Word}

/-- The facts survive if the inputs and these fields do. -/
theorem Programmed.kept (h : Programmed p I m vm data room limit program)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (fields : ∀ off ∈ [144, 384, 392, 400, 408],
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    Programmed p J heap vm data room limit program := {
  h with
  limit := (fields 144 (by simp)).trans h.limit
  version := (fields 384 (by simp)).trans h.version
  pointer := (fields 392 (by simp)).trans h.pointer
  size := (fields 400 (by simp)).trans h.size
  room := (fields 408 (by simp)).trans h.room
  bytes := ⟨h.bytes.1.mono fun x s => ⟨s.1, (same x s.2).1⟩, fun i lt =>
    (same _ (h.bytes.1.2 i lt).2).2.trans (h.bytes.2 i lt)⟩ }

/-- The run of a script keeps the program. -/
theorem Programmed.went (h : Programmed j.p w.I m j.pl.vm data room limit program)
    (went : Went j w w' cost m heap) (ready : Ready j w m) :
    Programmed j.p w'.I heap j.pl.vm data room limit program := by
  refine h.kept (fun x mem => ⟨(went.inputs x).mpr (.inl mem),
    (ready.stretch (loop_stretch went.spent)).1 x mem⟩) fun off mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact went.rest_read ready (o := 128) (k := 32) 144 8 (.head _) (by decide)
  · exact went.rest_read ready (o := 384) (k := 48) 384 8 (.tail _ (.tail _ (.head _))) (by decide)
  · exact went.rest_read ready (o := 384) (k := 48) 392 8 (.tail _ (.tail _ (.head _))) (by decide)
  · exact went.rest_read ready (o := 384) (k := 48) 400 8 (.tail _ (.tail _ (.head _))) (by decide)
  · exact went.rest_read ready (o := 384) (k := 48) 408 8 (.tail _ (.tail _ (.head _))) (by decide)

end BtcLean.Impl.ISA.Loop

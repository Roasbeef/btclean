import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.Chain.HoldState

/-!
  # A callee that reads the other storage of a function

  Checked claims:
  * `HoldState.reads`: a callee can start that writes ranges of the function and reads ranges that
    the function only reads.
  * `HoldState.frozen`: writes to ranges of the function leave the code alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {S : Given} {H : HoldSite}
  {f n rs ks : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {depth d e k : Nat} {q : Nat → Word} {m : Memory}

/-- A callee can start. It writes the ranges `rs` and reads those of `ks`. -/
theorem HoldState.reads (run : HoldState G V S H f n s t l W depth e q m)
    (link : (q 1).toNat % 2 = 0) (sub : Covered rs f) (use : ∀ r ∈ ks, r ∈ H.kept)
    (deep : d ≤ depth) (cheap : k ≤ e) (separate : Separate rs []) :
    Ready G S q m rs ks d k := by
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have both : Covered rs (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := wide r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  have far : ∀ r ∈ rs, Away r ks := fun r mem u at_ x hit other => by
    obtain ⟨w, one, part⟩ := wide r mem
    exact run.clear u (use u at_) w one x other (part x hit)
  refine run.now.ready .refl link run.top run.thread wide both
    (fun r mem => ⟨r, List.mem_append_right _ (use r mem), .refl⟩) deep cheap ?_
  clear sub wide both
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨fun u mem => ?_, ih separate.2 fun r mem => far r (.tail _ mem)⟩
    exact (List.mem_append.mp mem).elim
      (fun mem => separate.1 u (List.mem_append_left _ mem)) (far r (.head _) u)

/-- The rest of the run may use a value in the memory. -/
theorem leads_read {a w pc : Word} {z : Nat} {post : State → Prop} (read : readLE m a z = w)
    (rest : readLE m a z = w → Leads G.p G.lib ⟨pc, q, m⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := rest read

/-- Writes to ranges of the function leave the code alone. -/
theorem HoldState.frozen {heap : Memory} (run : HoldState G V S H f n s t l W depth e q m)
    (stores : Changes rs m heap) (sub : Covered rs f) : Frozen G.p m heap := fun y no =>
  stores y (outside_iff.mpr fun r mem hit => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact no (run.now.able u (.tail _ (.tail _ (.tail _ one))) y (part y hit)).1)

end BtcLean.Impl.ISA.RV64.Chain

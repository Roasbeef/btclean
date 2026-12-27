import BtcLean.Impl.ISA.X86.InterpreterPushFit
import BtcLean.Impl.ISA.X86.InterpreterPushGrowCode
import BtcLean.Impl.ISA.X86.InterpreterRegrown

/-!
  # A push onto any script stack on x86-64

  A full outer block is replaced by one of twice the size.

  Checked claims:
  * `pushOpcode`: the handler reaches the size check with the payload on the
    stack. It uses at most two requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out array a : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k j n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post : State → Prop}

/-- A push onto a full stack. -/
private theorem pushRegrown (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room last
      out cap rows [])
    (full : rows.length = cap) (few : rows.length ≤ 4000256)
    (site : EvalSite fs E (evalEntry + 1754) u) (short : last.length ≤ 520)
    (run : E.closed = 4294967295#64)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have itemAt := cell 136#64 8 (E.sp + 288#64) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, call, dst, pos, src⟩ := pushFull (f := f) (fs := fsV) linked room' top frame
    vecAt itemAt readVec h.stack.last (full ▸ h.stack.stop)
  have dfT := path.direction.trans df
  have stage : Stage H S base start E mine (k + 1 + units (24 * grown rows.length)) t.mem n old room
      last out cap rows [] :=
    h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (stage.grow fixed (stage.slotItem fixed stage.payload (by decide) (by decide)
    fun b mem => List.mem_append_left _ mem) call dfT (by decide) dst (pos.trans (by rw [full])) src
    full few short fun v array a siteV _ stageV => ?_)
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have cellV (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := stageV.cells _ mem
  have alt := cellV 320#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cellV 328#64 8 E.altLast (by simp [EvalCall.cells])
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, topZ, frameZ, scriptZ, r13, r15, r2, keep, cond⟩ :=
    pushGrown (f := fV) (fs := fsW) linkedV room' topV (keptV.2.1.trans frame) keptV.1 readVec
      stageV.stack.first (count := rows.length + 1) (by simpa using stageV.stack.last) (by omega)
      fixed.apart alt altEnd
  refine .code pathZ (next z old room last array _
    (rows ++ [{ ptr := a, cap := last.length, bytes := last }]) ⟨pcZ, topZ, frameZ,
    scriptZ.trans (keptV.2.2.1.trans script), tlsZ, pathZ.direction.trans dfV⟩ r13 r15
    (by simpa using r2) stackItems_snoc
    (stageV.reset fixed keep (by decide) (by decide) (cond.trans run.symm)))

/-- The push handler from its first instruction to the size check. -/
theorem pushOpcode (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows [])
    (few : rows.length ≤ 4000256) (site : EvalSite fs E (evalEntry + 1754) u)
    (short : last.length ≤ 520)
    (run : E.closed = 4294967295#64)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  by_cases full : rows.length = cap
  · rw [growth_full full.ge] at h
    exact pushRegrown fixed h full few site short run next
  · have := h.stack.fits
    exact pushFit fixed h.fewer (by omega) (by omega) site short run next

end BtcLean.Impl.ISA.X86.Interpreter

import BtcLean.Impl.ISA.Core.LegacyField
import BtcLean.Impl.ISA.RV64.CheckSchnorrReply
import BtcLean.Impl.ISA.RV64.CheckSchnorrReturn

/-!
  # The two results of RV64 CheckSchnorrSignature

  After the prologue the function and its calls write the two local
  objects, the output cache and the stack below the frame.

  Checked claims:
  * The code, the saved registers and the stack guard survive all of these
    writes.
  * A failure stores the number of its error and returns false.
  * A good signature returns true.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core (SchnorrPlaces outputCache)
open Core.Bip341 (ExecData)
open Core.SchnorrVerdict (number report)
open CoreSha (saved)
open Hasher (Env Point)
open StackBlock (Within spots clearSpot spots_cover)

set_option maxRecDepth 65536

/-- The ranges of the stack that change after the prologue. -/
abbrev work : List (Word × Nat) := [(block.1, 49408), (56#64, 64)]

/-- All ranges that change after the prologue, except for the error. -/
abbrev writes (sp : Word) (P : SchnorrPlaces) : List (Word × Nat) :=
  P.spare ++ spots sp work

variable {p : Permissions} {lib : Library} {sp cell : Word} {s t : State} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension} {m : Memory} {g : Nat → Word} {os : List (Word × Nat)}

/-- The memory after the prologue of this call. -/
abbrev begun (s : State) (sp cell : Word) : Memory :=
  framed s.mem sp (readLE s.mem cell 8) s.regs

/-- Every range of the block is writable. -/
theorem Request.own (r : Request p lib sp cell s P ctx input out annex ext)
    (fit : Within block os) :
    ∀ q ∈ spots sp os, Span p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact Stack.part r.stack.write o.1 o.2 (fit o inside)

/-- All changed ranges are writable. -/
theorem Request.owned (r : Request p lib sp cell s P ctx input out annex ext) :
    ∀ q ∈ writes sp P, Span p.writable q.1 q.2 := by
  intro q mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    swap
    · exact (r.idle q mem).1
    simp only [outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simpa using r.cacheWrite.field 0 32 (by decide)
    · have := r.cacheWrite.field 32 1 (by decide)
      rwa [BitVec.add_assoc] at this
  · exact r.own (by decide) q mem

private theorem join {rs qs : List (Word × Nat)} {a : Word} {n : Nat} (one : Clear rs a n)
    (two : Clear qs a n) : Clear (rs ++ qs) a n := fun q mem =>
  (List.mem_append.mp mem).elim (one q) (two q)

/-- The two caches lie outside the frame. -/
theorem Request.cacheSlot (r : Request p lib sp cell s P ctx input out annex ext) (o : Word)
    (n : Nat) (fit : Within block [(o, n)]) : Clear P.spare (sp + o) n := by
  refine join ?_ fun q mem => ((r.idle q mem).2.clear fit (sp + o, n) (by simp [spots])).flip
  have away := r.operands.given.area.2.clear fit (sp + o, n) (by simp [spots])
  intro q mem
  simp only [outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (away.field 88 32 (by decide)).flip
  · exact (away.field 120 1 (by decide)).flip

/-- What the function needs until its return. -/
theorem Request.later (r : Request p lib sp cell s P ctx input out annex ext)
    (keep : Changes (writes sp P) (begun s sp cell) m) :
    Texts p m ∧ Kept m sp (readLE s.mem cell 8) s.regs ∧
      XOnly.Globals p block sp cell m ∧ readLE m cell 8 = readLE s.mem cell 8 ∧
      Changes (P.spare ++ [(sp + block.1, block.2)]) s.mem m := by
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  obtain ⟨g1, same1⟩ := r.globals.after first (r.own (by decide)) (by decide)
  have fit : Within block work := by decide
  obtain ⟨g2, same2⟩ := g1.survive keep r.owned
    ⟨join r.cacheContext.got (r.globals.table.clear fit),
      join r.cacheContext.slot (r.globals.slot.clear fit),
      join r.cacheContext.context (r.globals.context.clear fit)⟩
    (join r.cacheGuard.2 (r.globals.got.2.clear fit))
    (join r.cacheGuard.1 (r.globals.guard.2.clear fit))
  refine ⟨(r.texts.after first (r.own (by decide))).after keep r.owned,
    (framed_kept _ _ _ _).after keep ?_, g2, same2.trans same1, ?_⟩
  · have slot (o : Word) (one : Within block [(o, 8)])
        (two : ∀ q ∈ work, ∀ i : Fin 8, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
        Clear (writes sp P) (sp + o) 8 := join (r.cacheSlot o 8 one) (clearSpot sp o 8 two)
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide), by simp⟩
  · have one := StackBlock.spots_block (rs := P.spare) (z := block)
      (first.mono fun q mem => List.mem_append_right _ mem) (by decide)
    exact one.trans (StackBlock.spots_block keep fit)

/-- The live registers hold the arguments that the return needs. -/
structure Holds (g : Nat → Word) (s : State) (P : SchnorrPlaces) (cell : Word) : Prop where
  /-- S2 is the place for the error. -/
  err : g 18 = P.err
  /-- S5 is the address of the guard. -/
  guard : g 21 = cell
  /-- The registers that the function does not save. -/
  rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = s.regs j

/-- A good signature returns true. -/
theorem accepted (r : Request p lib sp cell s P ctx input out annex ext) (live : Holds g s P cell)
    (h : Point routine sp (begun s sp cell) (writes sp P) g 230#64 t) (one : t.regs 10 = 1)
    (given : ExecData p.readable block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (.ok ())) t := by
  obtain ⟨texts, held, globals, same, whole⟩ := r.later h.mem
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  obtain ⟨u, path, pt, mem, val⟩ := goodSite h env one
  rw [← mem] at env held same given whole
  obtain ⟨v, more, pc, vmem, top, res, regs⟩ := finish true pt env held live.guard
    ⟨globals.round, globals.guard.1⟩ same r.link live.rest fun _ => val
  rw [← vmem] at given whole
  refine .code (path.trans more) (.done ⟨pc, top.trans r.top.symm, regs, res, by simp, given, ?_⟩)
  simpa [report] using whole

private theorem load4 (m : Memory) (a w : Word) :
    readLE (storeLE 4 m a w) a 4 = (w.truncate 32).zeroExtend 64 := by
  apply Core.Legacy.Field.read4
  intro j hj
  have off : (a + Tokenizer.word j - a).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, Tokenizer.word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [storeLE, off, ite_eq_left hj]

/-- A failure stores the number of its error and returns false. -/
theorem refused {off : Word} {e : SpendError}
    (r : Request p lib sp cell s P ctx input out annex ext) (live : Holds g s P cell)
    (h : Point routine sp (begun s sp cell) (writes sp P) g off t)
    (which : off = 88#64 ∨ off = 246#64 ∨ off = 230#64) (at_ : off = 88#64 → t.regs 17 = P.err)
    (rejected : off = 230#64 → t.regs 10 = 0) (code : reason off = number e)
    (given : ExecData p.readable block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (.error e)) t := by
  obtain ⟨texts, held, globals, same, whole⟩ := r.later h.mem
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  obtain ⟨u, path, pc, top, kept, mem⟩ := errorSite h env which at_ rejected live.err
    fun some => (r.errArea some).1
  have result (texts : Texts p u.mem) (held : Kept u.mem sp (readLE s.mem cell 8) s.regs)
      (same : readLE u.mem cell 8 = readLE s.mem cell 8)
      (given : ExecData p.readable block sp u.mem P.exec ctx.index ctx.tx.body annex ext)
      (whole : Changes (report P.err (.error e) ++ P.spare ++
        [(sp + block.1, block.2)]) s.mem u.mem)
      (stored : P.err ≠ 0 → readLE u.mem P.err 4 = number e) :
      Served p lib (Reply p sp s P ctx annex ext (.error e)) t := by
    have env : Env routine p sp u.mem := by
      simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
    have pt : Point routine sp u.mem [] g 100#64 u := ⟨pc, top, kept, Changes.refl⟩
    obtain ⟨v, more, vpc, vmem, vtop, res, regs⟩ := finish false pt env held live.guard
      ⟨globals.round, globals.guard.1⟩ same r.link live.rest (by simp)
    rw [← vmem] at given whole stored
    refine .code (path.trans more) (.done ⟨vpc, vtop.trans r.top.symm, regs, res, ?_, given,
      whole⟩)
    intro e' eq some
    cases eq
    exact stored some
  by_cases null : P.err = 0
  · rw [failed, ite_eq_left null] at mem
    rw [← mem] at texts held same given whole
    exact result texts held same given (by simpa [report, null] using whole) (absurd null)
  · rw [failed, ite_eq_right null] at mem
    obtain ⟨write, away, one, two⟩ := r.errArea null
    have step : Changes [(P.err, 4)] t.mem u.mem :=
      mem ▸ Changes.store (base := P.err) (size := 4) (by simp) (off := 0) (by decide) (by simp) _ _
    have slot (o : Word) (fit : Within block [(o, 8)]) : Clear [(P.err, 4)] (sp + o) 8 :=
      Clear.single (away.clear fit (sp + o, 8) (by simp [spots])).flip
    refine result (texts.after step (by simpa using write.2)) (held.after step ?_)
      ((step.read (.single one)).trans same) (given.keep step (.single two)) ?_ fun _ => ?_
    · simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
      exact ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide),
        slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide),
        slot _ (by decide), slot _ (by decide), by simp⟩
    · have : report P.err (.error e) = [(P.err, 4)] := by
        rw [report, ite_eq_right null]
      rw [this]
      exact (whole.mono fun q mem => List.mem_cons_of_mem _ mem).trans
        (step.mono fun q mem => List.mem_cons.mpr (.inl (List.mem_singleton.mp mem)))
    · rw [mem, ← code]
      refine (load4 _ _ _).trans ?_
      rcases which with rfl | rfl | rfl <;> decide

end BtcLean.Impl.ISA.RV64.CheckSchnorr

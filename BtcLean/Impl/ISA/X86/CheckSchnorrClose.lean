import BtcLean.Impl.ISA.Core.LegacyField
import BtcLean.Impl.ISA.X86.CheckSchnorrPoint
import BtcLean.Impl.ISA.X86.CheckSchnorrReply
import BtcLean.Impl.ISA.X86.CheckSchnorrSites

/-!
  # The two results of x86-64 CheckSchnorrSignature

  Every failure stores the number of its error. All paths meet at the
  epilogue.

  Checked claims:
  * The code, the saved registers and the stack guard survive all writes
    of the function.
  * A failure stores the number of its error and returns false.
  * A good signature returns true.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core (SchnorrPlaces outputCache)
open Core.Bip341 (ExecData)
open Core.SchnorrVerdict (number report)
open Hasher (user)
open StackBlock (Within spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp top off : Word} {s t : State} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension} {m heap : Memory} {g : Nat → Word} {os : List (Word × Nat)}

/-- Every range of the owned part of the block is writable. -/
theorem Request.own (r : Request p lib sp s P ctx input out annex ext) (fit : Within owned os) :
    ∀ q ∈ spots sp os, UserSpan p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := r.room.write.field (o.1 - owned.1).toNat o.2 (fit o inside)
  rwa [show sp - BitVec.ofNat 64 49384 = sp + owned.1 by
    rw [BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide),
    StackBlock.rebase owned] at this

/-- All changed ranges are writable. -/
theorem Request.writable (r : Request p lib sp s P ctx input out annex ext) :
    ∀ q ∈ writes sp P, UserSpan p.writable q.1 q.2 := by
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
theorem Request.cacheSlot (r : Request p lib sp s P ctx input out annex ext) (o : Word)
    (n : Nat) (fit : Within block [(o, n)]) : Clear P.spare (sp + o) n := by
  refine join ?_ fun q mem => ((r.idle q mem).2.clear fit (sp + o, n) (by simp [spots])).flip
  have away := r.operands.given.area.2.clear fit (sp + o, n) (by simp [spots])
  intro q mem
  simp only [outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (away.field 88 32 (by decide)).flip
  · exact (away.field 120 1 (by decide)).flip

/-- What the function needs until its return. -/
theorem Request.later (r : Request p lib sp s P ctx input out annex ext)
    (keep : Changes (writes sp P) s.mem m) :
    Texts p m ∧ XOnly.Globals p block sp s.fsBase m ∧
      readLE m (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 := by
  have fit : Within block [owned] := by decide
  obtain ⟨g, same⟩ := r.globals.survive keep r.writable
    ⟨join r.cacheContext.slot (r.globals.slot.clear fit),
      join r.cacheContext.context (r.globals.context.clear fit)⟩
    (join r.cacheGuard (r.globals.guard.2.clear fit))
  exact ⟨r.texts.after keep r.writable, g, same⟩

/-- The saved words lie above all ranges that change after the prologue. -/
theorem Request.slots (r : Request p lib sp s P ctx input out annex ext) {guard back : Word}
    {vals : Nat → Word} (h : Slots m sp (saved vals guard back))
    (keep : Changes (P.spare ++ spots sp [(block.1, 49464)]) m heap) :
    Slots heap sp (saved vals guard back) :=
  h.changes (lo := 88) (n := 72) keep
    (join (r.cacheSlot 88 72 (by decide)) (clearSpot sp 88 72 (by decide))) (by simp [saved])

/-- From the epilogue the function returns with the values in place. -/
private theorem finish (r : Request p lib sp s P ctx input out annex ext)
    {verdict : Except SpendError Unit} (site : CallSite sp s.fsBase g (here + 116) t)
    (text : Text p t.mem)
    (same : readLE t.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8)
    (slots : Slots t.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 152#64) 8)))
    (val : (t.regs 0).truncate 8 = if verdict.isOk then 1#8 else 0#8)
    (stored : ∀ e, verdict = .error e → P.err ≠ 0 → readLE t.mem P.err 4 = number e)
    (given : ExecData (user p) block sp t.mem P.exec ctx.index ctx.tx.body annex ext)
    (whole : Changes (report P.err verdict ++ P.spare ++
      [(sp + owned.1, owned.2)]) s.mem t.mem) :
    Served p lib (Reply p sp s P ctx annex ext verdict) t := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path, upc, utop, regs, utls, umem, res⟩ := leave (g := s.regs) (f := f0) text
    r.room top r.globals.guard.1 same slots r.link
  subst umem
  refine .code path (.done ⟨⟨?_, ?_, regs, utls, path.direction.trans df⟩, ?_, stored, given,
    whole⟩)
  · rw [upc, r.top]
  · rw [utop, r.top, BitVec.add_assoc]
    rfl
  · rw [res]
    exact val

/-- A good signature returns true. -/
theorem accepted (r : Request p lib sp s P ctx input out annex ext)
    (h : Point sp s (writes sp P) g sp 308 t)
    (one : (t.regs 0).truncate 8 = 1#8)
    (given : ExecData (user p) block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (.ok ())) t := by
  obtain ⟨texts, -, same⟩ := r.later h.mem
  have whole := h.mem
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨⟨pc, top, kept, tls, df⟩, slots, -⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path, upc, utls, umem, utop, ukept, val⟩ := goodSite (f := f0) (fs := s.fsBase)
    texts.check one
  rw [← umem] at texts same slots given whole
  refine .code path (finish r ⟨upc, utop.trans top, fun j mem => (ukept j mem).trans (kept j mem),
    utls, path.direction.trans df⟩ texts.check same slots (by rw [val]; exact one) (by simp)
    given ?_)
  simpa [report, writes, spots] using whole

private theorem load4 (m : Memory) (a w : Word) :
    readLE (storeLE 4 m a w) a 4 = (w.truncate 32).zeroExtend 64 := StackReads.four m a w

/-- A failure stores the number of its error and returns false. -/
theorem refused {e : SpendError} (r : Request p lib sp s P ctx input out annex ext)
    (h : Point sp s (writes sp P) g sp off t) (errAt : g 12 = P.err)
    (which : off = 101 ∨ off = 344 ∨ off = 308)
    (rejected : off = 308 → (t.regs 0).truncate 8 = 0#8) (code : reason off = number e)
    (given : ExecData (user p) block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (.error e)) t := by
  obtain ⟨texts, -, same⟩ := r.later h.mem
  have whole := h.mem
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨⟨pc, top, kept, tls, df⟩, slots, -⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path, upc, utls, umem, utop, ukept, val⟩ := errorSite (f := f0) (fs := s.fsBase)
    texts.check ((kept 12 (by decide)).trans errAt) which rejected fun some => (r.errArea some).1
  have site : CallSite sp s.fsBase g (here + 116) u := ⟨upc, utop.trans top,
    fun j mem => (ukept j mem).trans (kept j mem), utls, path.direction.trans df⟩
  by_cases null : P.err = 0
  · rw [failed, ite_eq_left null] at umem
    rw [← umem] at texts same slots given whole
    exact .code path (finish r site texts.check same slots val (fun _ _ some => absurd null some)
      given (by simpa [report, null, writes, spots] using whole))
  · rw [failed, ite_eq_right null] at umem
    obtain ⟨write, away, one, two⟩ := r.errArea null
    have step : Changes [(P.err, 4)] m0 u.mem :=
      umem ▸ Changes.store (base := P.err) (size := 4) (by simp) (off := 0) (by decide) (by simp)
        _ _
    have slot : Clear [(P.err, 4)] (sp + 88) 72 :=
      Clear.single (away.clear (os := [(88, 72)]) (by decide) (sp + 88, 72) (by simp [spots])).flip
    refine .code path (finish r site (texts.after step (by simpa using write)).check
      ((step.read (.single one)).trans same)
      (slots.changes (lo := 88) (n := 72) step slot (by simp [saved])) val (fun e' eq _ => ?_)
      (given.keep step (.single two)) ?_)
    · cases eq
      rw [umem, ← code]
      refine (load4 _ _ _).trans ?_
      rcases which with rfl | rfl | rfl <;> decide
    · have : report P.err (.error e) = [(P.err, 4)] := by
        rw [report, ite_eq_right null]
      rw [this]
      exact (whole.mono fun q mem => List.mem_cons_of_mem _ mem).trans
        (step.mono fun q mem => List.mem_cons.mpr (.inl (List.mem_singleton.mp mem)))

end BtcLean.Impl.ISA.X86.CheckSchnorr

import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.SchnorrHashStage
import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # The code blocks of RV64 XOnlyPubKey::VerifySchnorr

  The method parses the key into a local object and passes that object to
  the BIP340 verifier. Each call is followed by a test of its result.

  Checked claims:
  * The prologue calls the parser with the key and the local object.
  * After a good parse the verifier gets the signature, the message and
    the object. After a bad one the result is false.
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (below saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of XOnlyPubKey::VerifySchnorr. -/
abbrev verifyBase : Word := coreRV64XOnlyVerifySchnorrBase

/-- The method with its 144-byte frame. -/
abbrev verifyRoutine : Routine where
  base := verifyBase
  code := coreRV64XOnlyVerifySchnorr
  size := 4240

/-- The frame after the prologue, from the registers at entry. -/
def verifyFramed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 120#64) (r 9)
  let m := storeLE 8 m (sp + 88#64) guard
  let m := storeLE 8 m (sp + 136#64) (r 1)
  let m := storeLE 8 m (sp + 128#64) (r 8)
  let m := storeLE 8 m (sp + 112#64) (r 18)
  let m := storeLE 8 m (sp + 104#64) (r 19)
  storeLE 8 m (sp + 0#64) (r 12)

/-- The slot of each saved register. -/
def verifyTable : List (Word × Nat) :=
  [(104#64, 19), (112#64, 18), (120#64, 9), (128#64, 8), (136#64, 1)]

/-- The registers and the guard are in their slots. -/
abbrev VerifyKept := Hasher.Kept verifyTable 88#64

/-- The live registers of the method after the prologue. -/
def verifyLive (g : Nat → Word) (sp msg cell : Word) : Nat → Word :=
  fun j => if j = 8 then msg else if j = 9 then cell else if j = 18 then sp + 24#64
    else if j = 19 then coreRV64SecpContextSlotBase else g j

variable {p : Permissions} {sp cell guard sig : Word} {m : Memory} {r g : Nat → Word} {t : State}

/-- The prologue writes only the frame. -/
theorem verifyFramed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 144)]) m (verifyFramed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 144)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 144) :
      Changes (spots sp [(0#64, 144)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 144)) (by simp) fit b v)
  unfold verifyFramed
  iterate 7
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem verifyFramed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    VerifyKept (verifyFramed m sp guard r) sp guard r ∧
      readLE (verifyFramed m sp guard r) (sp + 0#64) 8 = r 12 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp (disch := decide) only [verifyTable, List.forall_mem_cons, verifyFramed,
      DisjointRead.read_field, Scan.read_eight, List.not_mem_nil, false_implies, implies_true,
      and_self]
  · simp (disch := decide) only [verifyFramed, DisjointRead.read_field, Scan.read_eight]
  · exact Scan.read_eight _ _ _

/-- A frame store leaves a caller word unchanged. -/
private theorem skip {a : Word} {k : Nat} (h : Foreign verifyRoutine p sp a k) {heap : Memory}
    {o v : Word} (fit : (o - below.1).toNat + 8 ≤ 4240) :
    readLE (storeLE 8 heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, 8)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, 8) (by simp [spots])) heap v

/-- The prologue and the call of the parser. -/
theorem parseSite (env : Env verifyRoutine p sp m) (top : r 2 = sp + 144#64) (len : r 13 = 64)
    (got : Foreign verifyRoutine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign verifyRoutine p sp cell 8) (round : cell.toNat % 8 = 0)
    (ctxGot : Foreign verifyRoutine p sp coreRV64SecpContextGOTBase 8)
    (ctxLink : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase)
    (slot : Foreign verifyRoutine p sp coreRV64SecpContextSlotBase 8)
    (ctx : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives p ⟨verifyBase, r, m⟩ (fun t =>
      t.pc = coreRV64SecpXOnlyParseBase ∧ t.mem = verifyFramed m sp (readLE m cell 8) r ∧
      t.regs 1 = verifyBase + 62#64 ∧ t.regs 2 = sp ∧
      (∀ j ∈ saved, t.regs j = verifyLive r sp (r 11) cell j) ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sp + 24#64 ∧ t.regs 12 = r 10) := by
  have code : Mapped verifyBase coreRV64XOnlyVerifySchnorr m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign verifyRoutine p sp (verifyBase + 7070170#64) 8 := got
  replace link : readLE m (verifyBase + 7070170#64) 8 = cell := link
  replace ctxGot : Foreign verifyRoutine p sp (verifyBase + 7080250#64) 8 := ctxGot
  replace ctxLink : readLE m (verifyBase + 7080250#64) 8 =
    coreRV64SecpContextSlotBase := ctxLink
  rv_window code ex
  rv_store env code ex verifyBase coreRV64XOnlyVerifySchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex verifyBase coreRV64XOnlyVerifySchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (config := { decide := true }) only [len, ↓reduceIte]
  rv_window code ex
  have keep {a : Word} {k : Nat} (h : Foreign verifyRoutine p sp a k) :=
    h.keep (verifyFramed_changes m sp (readLE m cell 8) r) (by decide)
  have one := (keep ctxGot).trans ctxLink
  have two := (keep slot).trans ctx
  simp only [verifyFramed] at one two
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, one, two]
  refine ⟨⟨by decide, ctxGot.1⟩, ⟨by decide, slot.1⟩, _, .refl, by dsimp only; decide, rfl, rfl,
    shape, ?_, rfl, rfl, rfl⟩
  exact saved_all.mpr (by repeat' constructor)

/-- Take a point of the method apart. -/
local macro "verify_open " h:ident env:ident t:ident " as " r:ident mem:ident top:ident
    kept:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $mem:ident⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace $top : $r 2 = _ := $top
     replace $kept : ∀ j ∈ CoreSha.saved, $r j = _ := $kept
     have $code:ident : Mapped verifyBase coreRV64XOnlyVerifySchnorr $mem := Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

variable {rs : List (Word × Nat)} {msg : Word}

/-- After a failed parse the result is false. -/
theorem parseFailed (h : Point verifyRoutine sp m rs g 62#64 t) (env : Env verifyRoutine p sp t.mem)
    (bad : t.regs 10 = 0) :
    CheckedArrives p t (fun u => Point verifyRoutine sp m rs g 90#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = 0) := by
  verify_open h env t as r mem top kept change code ex
  replace bad : r 10 = 0 := bad
  rv_window code ex
  simp (config := { decide := true }) only [bad, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- After a good parse the verifier is called. -/
theorem verifySite (h : Point verifyRoutine sp m rs g 62#64 t) (env : Env verifyRoutine p sp t.mem)
    (good : t.regs 10 = 1) (msgAt : g 8 = msg) (obj : g 18 = sp + 24#64)
    (slotAt : g 19 = coreRV64SecpContextSlotBase)
    (sigAt : readLE t.mem (sp + 0#64) 8 = sig)
    (slot : Span p.readable coreRV64SecpContextSlotBase 8)
    (ctx : readLE t.mem coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives p t (fun u => u.pc = coreRV64SecpSchnorrVerifyBase ∧ u.mem = t.mem ∧
      u.regs 1 = verifyBase + 86#64 ∧ u.regs 2 = sp ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.regs 10 = coreRV64SecpContextBase ∧ u.regs 11 = sig ∧ u.regs 12 = msg ∧
      u.regs 13 = 32 ∧ u.regs 14 = sp + 24#64) := by
  verify_open h env t as r mem top kept change code ex
  replace good : r 10 = 1 := good
  have r8 : r 8 = msg := (kept 8 (by decide)).trans msgAt
  have r18 : r 18 = sp + 24#64 := (kept 18 (by decide)).trans obj
  have r19 : r 19 = coreRV64SecpContextSlotBase := (kept 19 (by decide)).trans slotAt
  rv_window code ex
  simp (config := { decide := true }) only [good, ↓reduceIte]
  rv_window code ex
  simp only [top, r19, r18, r8, ctx]
  refine ⟨⟨by have := env.aligned; omega, by simpa using env.load 0#64 8 (by decide)⟩,
    ⟨by decide, slot⟩, _, .refl, by dsimp only; decide, rfl, rfl, top, by rv_saved kept, rfl, ?_,
    rfl, rfl, rfl⟩
  change readLE mem sp 8 = sig
  simpa using sigAt

/-- With the guard intact the method continues at the epilogue. The result
of the verifier becomes a Boolean first. -/
theorem guardSite (called : Bool)
    (h : Point verifyRoutine sp m rs g (if called then 86#64 else 90#64) t)
    (env : Env verifyRoutine p sp t.mem) (own : readLE t.mem (sp + 88#64) 8 = guard)
    (global : g 9 = cell) (live : DataAccess p.readable cell 8)
    (same : readLE t.mem cell 8 = guard) (ok : Bool) (res : t.regs 10 = if ok then 1 else 0) :
    CheckedArrives p t (fun u => Point verifyRoutine sp m rs g 100#64 u ∧ u.mem = t.mem ∧
      u.regs 10 = if ok then 1 else 0) := by
  verify_open h env t as r mem top kept change code ex
  replace res : r 10 = if ok then 1 else 0 := res
  replace own : readLE mem (sp + 88) 8 = guard := own
  have r9 : r 9 = cell := (kept 9 (by decide)).trans global
  cases called
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    rv_window code ex
    simp only [top, r9, own, same]
    refine ⟨env.get (by decide), live, ?_⟩
    simp only [BitVec.xor_self]
    refine ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, ?_⟩
  · exact res
  · cases ok <;> simp [put_apply, res]

/-- The epilogue returns to the caller. -/
theorem verifyLeave (h : Point verifyRoutine sp m rs g 100#64 t)
    (env : Env verifyRoutine p sp t.mem) (held : VerifyKept t.mem sp guard r)
    (even : r 1 &&& ~~~1 = r 1) (rest : ∀ j ∈ saved, j ∉ [8, 9, 18, 19] → g j = r j) :
    Returns p t (fun u => u.pc = r 1 ∧ u.mem = t.mem ∧ u.regs 2 = sp + 144#64 ∧
      u.regs 10 = t.regs 10 ∧ ∀ j ∈ saved, u.regs j = r j) := by
  verify_open h env t as q mem top kept change code ex
  have exec : Need (some p) (fun p => TextAccess p verifyBase coreRV64XOnlyVerifySchnorr.size) :=
    Need.some.mpr ex
  change RunToRetC (some p) _ _
  rv_block code
  rw [top]
  iterate 5 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [verifyTable, List.forall_mem_cons] at regs
  obtain ⟨s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [8, 9, 18, 19]) : q j = r j :=
    (kept j mem).trans (rest j mem no)
  refine ⟨(congrArg (· &&& ~~~1) ra).trans even, trivial, rfl, trivial, saved_all.mpr ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.XOnly

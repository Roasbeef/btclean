import BtcLean.Impl.ISA.Core.PushOnlyStep
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.RV64.CorePushOnlyCode
import BtcLean.Impl.ISA.RV64.CorePushOnlyEnv
import BtcLean.Impl.ISA.RV64.CoreReader

/-!
  # IsPushOnly on RV64

  The function returns one if the script only pushes data, and zero
  otherwise. It writes only to its own stack.

  Checked claims:
  * The loop decides the rest of the script from any token boundary.
  * A call returns the value of the reference function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots spots_cover)

variable {p : Permissions} {m : Memory} {sp cell guard back obj data : Word} {r g : Nat → Word}
  {code : List UInt8} {k : Nat} {u : State}

/-- What holds after the return. -/
def PushDone (sp back : Word) (g : Nat → Word) (m : Memory) (code : List UInt8)
    (v : State) : Prop :=
  CallSite (sp + 96#64) g back v ∧ Changes (spots sp pushSlots) m v.mem ∧
    v.regs 10 = if Script.isPushOnly code then 1 else 0

/-- The loop's registers are callee-saved. -/
private theorem keepPush {t : Nat → Word} (h : PushRegs sp cell obj r)
    (same : ∀ j ∈ 2 :: saved, t j = r j) : PushRegs sp cell obj t := by
  obtain ⟨r2, r20, r21, r8, r18, r9, r19⟩ := h
  have keep (j) (mem : j ∈ 2 :: saved) := same j mem
  exact ⟨(keep 2 (by decide)).trans r2, (keep 20 (by decide)).trans r20,
    (keep 21 (by decide)).trans r21, (keep 8 (by decide)).trans r8,
    (keep 18 (by decide)).trans r18, (keep 9 (by decide)).trans r9,
    (keep 19 (by decide)).trans r19⟩

/-- So are the others. -/
private theorem rest_saved : ∀ j ∈ pushRest, j ∈ 2 :: saved := by decide

/-- The slots of the kept values. -/
private theorem push_slots : cellSlots (pushSaved guard back g) =
    [((24#64 : Word), 8), (40#64, 8), (48#64, 8), (56#64, 8), (64#64, 8), (72#64, 8), (80#64, 8),
      (88#64, 8)] := rfl

/-- One call of the reader. -/
private theorem readOne (room : Room p 4000 96 0 sp) {c : State}
    (env : PushEnv p sp cell guard obj data code c.mem) (inside : k ≤ code.length)
    (call : Calling sp r m coreRV64GetOpBase (pushFrom + 72) c)
    (iter : c.regs 10 = sp + 8#64) (dst : c.regs 12 = sp + 20#64) (null : c.regs 13 = 0)
    (stop : c.regs 11 = data + word code.length)
    (cursor : readLE c.mem (sp + 8#64) 8 = data + word k)
    (kept : Cells c.mem sp (pushSaved guard back g)) :
    ∃ w, CheckedTrace p c w ∧ CallSite sp r (pushFrom + 72) w ∧
      Changes (spots sp pushSlots) c.mem w.mem ∧ Cells w.mem sp (pushSaved guard back g) ∧
      Core.ReadResult (code.drop k) (data + word k) (readLE w.mem (sp + 8#64) 8)
        (readLE w.mem (sp + 20#64) 4) (w.regs 10) := by
  have small := env.script.small
  have ends := env.ends
  have count : (code.drop k).length = code.length - k := List.length_drop
  have endAt : data + word code.length = data + word k + word (code.drop k).length := by
    rw [count, BitVec.add_assoc, X86.Counts.add, Nat.add_sub_cancel' inside]
  have part : Part (data + word k, (code.drop k).length) (data, code.length) := by
    refine Part.at_ (s := (data, code.length)) (word k) _ ?_
    rw [X86.Counts.value (by omega), count]
    exact (Nat.add_sub_cancel' inside).le
  have piece : ShaReply.argument c.mem (data + word k) (word (code.drop k).length) =
      code.drop k := by
    have := slice_part env.script.bytes (q := k) (n := code.length - k) (by omega) (by omega)
    rw [count, this]
    exact List.take_of_length_le (by rw [count])
  obtain ⟨w, path, site, same, result⟩ := CoreSpend.readToken (it := 8#64) (op := 20#64)
    (by decide) env.reader call (by decide) room env.seen iter dst null (stop.trans endAt) cursor
    (env.bytes.mono_right part).reads (env.script.read.field k _ (by omega)) (by omega)
    (by
      rw [BitVec.toNat_add, X86.Counts.value (by omega), Nat.mod_eq_of_lt (by omega), count]
      omega) piece
  exact ⟨w, path, site, spots_cover same (by decide),
    kept.changes same (spots_apart (by rw [push_slots]; decide)), result⟩

/-- The loop decides the rest of the script. -/
theorem pushLoop (room : Room p 4000 96 0 sp) (even : back.toNat % 2 = 0) (d : Nat) :
    ∀ (k : Nat) (u : State), code.length - k = d → k ≤ code.length →
      PushEnv p sp cell guard obj data code u.mem → u.pc = pushFrom + 80 →
      PushRegs sp cell obj u.regs → (∀ j ∈ pushRest, u.regs j = g j) →
      readLE u.mem (sp + 8#64) 8 = data + word k →
      Cells u.mem sp (pushSaved guard back g) →
      ∃ v, CheckedTrace p u v ∧ PushDone sp back g u.mem (code.drop k) v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k u size inside env pc regs rest cursor kept
    obtain ⟨pcU, r, m⟩ := u
    dsimp only at *
    subst pc
    obtain ⟨c, path, keptC, memC, stage⟩ := pushHead env.linked room regs env.script.object
      env.script.objectRead env.script.even env.script.small inside env.ends cursor
    have restC (j) (mem : j ∈ pushRest) := (keptC j (rest_saved j mem)).trans (rest j mem)
    have regsC := keepPush regs keptC
    by_cases last : k = code.length
    · rw [ite_eq_left last] at stage
      obtain ⟨pcC, rC, mC⟩ := c
      obtain ⟨pcC', one⟩ := stage
      dsimp only at *
      subst pcC' memC
      obtain ⟨v, back_, site, value, same⟩ := pushDone env.linked room regsC env.seen even kept
        restC
      refine ⟨v, path.trans back_, site, by rw [same]; exact .refl, ?_⟩
      rw [value, one, last, List.drop_length]
      simp [Script.isPushOnly]
    · rw [ite_eq_right last] at stage
      obtain ⟨pcC, link, iter, dst, null, stop⟩ := stage
      rw [← memC] at env cursor kept path ⊢
      obtain ⟨w, path2, site, same, keptW, result⟩ := readOne (r := c.regs) room env inside
        ⟨pcC, rfl, link, regsC.1, fun _ _ => rfl⟩ iter dst null stop cursor kept
      have envW := env.keep path2 same
      have sameW : ∀ j ∈ 2 :: saved, w.regs j = c.regs j :=
        List.forall_mem_cons.mpr ⟨site.top.trans regsC.1.symm, site.kept⟩
      have regsW := keepPush regsC sameW
      have restW (j) (mem : j ∈ pushRest) := (sameW j (rest_saved j mem)).trans (restC j mem)
      have some : code.drop k ≠ [] := by
        intro none
        have := congrArg List.length none
        rw [List.length_drop, List.length_nil] at this
        omega
      obtain ⟨op, byte, got, opcode, verdict⟩ := Core.pushOnly_result result some
      obtain ⟨pcW, rW, mW⟩ := w
      obtain ⟨pcW', -, -⟩ := site
      dsimp only at *
      subst pcW'
      obtain ⟨x, path3, memX, keptX, stage⟩ := pushRead envW.linked room regsW byte got opcode
      have regsX := keepPush regsW keptX
      have restX (j) (mem : j ∈ pushRest) := (keptX j (rest_saved j mem)).trans (restW j mem)
      have before := (path.trans path2).trans path3
      rw [← memX] at envW keptW same
      by_cases go : rW 10 = 1 ∧ op ≤ 0x60
      · rw [ite_eq_left go] at stage verdict
        obtain ⟨j, pos, le, moved, same2⟩ := verdict
        obtain ⟨v, back_, site, same3, value⟩ := ih (code.length - (k + j)) (by omega) (k + j) x
          rfl (by rw [List.length_drop] at le; omega) envW stage regsX restX
          (by rw [memX, moved, BitVec.add_assoc, X86.Counts.add]) keptW
        refine ⟨v, before.trans back_, site, same.trans same3, ?_⟩
        rw [value, ← List.drop_drop, same2]
      · rw [ite_eq_right go] at stage verdict
        obtain ⟨pcX, rX, mX⟩ := x
        obtain ⟨pcX', zero⟩ := stage
        dsimp only at *
        subst pcX'
        obtain ⟨v, back_, site, value, same3⟩ := pushDone envW.linked room regsX envW.seen even
          keptW restX
        refine ⟨v, before.trans back_, site, by rw [same3]; exact same, ?_⟩
        rw [value, zero, verdict]
        rfl

/-- A call of IsPushOnly returns the value of the reference function. -/
theorem pushOnly (room : Room p 4000 96 0 sp) (even : back.toNat % 2 = 0)
    (top : r 2 = sp + 96#64) (link : r 1 = back) (arg : r 10 = obj)
    (env : PushEnv p sp cell guard obj data code m) :
    ∃ v, CheckedTrace p ⟨pushEntry, r, m⟩ v ∧ PushDone sp back r m code v := by
  obtain ⟨u, path, pcU, topU, linkU, objU, dataU, keptU, same⟩ := pushFront env.linked room top
    arg link env.seen env.script.object env.script.objectRead env.script.even env.script.small
    env.object.reads
  have wide : Changes (spots sp pushSlots) m u.mem := spots_cover same (by decide)
  have envU := env.keep path wide
  obtain ⟨pcV, rU, mU⟩ := u
  dsimp only at *
  subst pcU
  obtain ⟨w, path2, pcW, regsW, restW, same2, cursor, kept⟩ := pushEnter envU.linked room topU
    objU linkU dataU envU.seen
  have wide2 : Changes (spots sp pushSlots) mU w.mem := spots_cover same2 (by decide)
  have envW := envU.keep path2 wide2
  have keptW : Cells w.mem sp (pushSaved guard back r) := by
    rw [saved_all] at keptU
    obtain ⟨-, -, u8, u9, u18, u19, u20, u21, -⟩ := keptU
    rwa [pushSaved, u8, u9, u18, u19, u20, u21] at kept
  obtain ⟨v, path3, site, same3, value⟩ := pushLoop room even _ 0 w rfl (Nat.zero_le _) envW pcW
    regsW (fun j mem => (restW j mem).trans (keptU j ((List.mem_cons.mp
      (rest_saved j mem)).resolve_left fun two => by subst two; revert mem; decide)))
    (cursor.trans (BitVec.add_zero data).symm) keptW
  exact ⟨v, (path.trans path2).trans path3, site, (wide.trans wide2).trans same3, value⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash

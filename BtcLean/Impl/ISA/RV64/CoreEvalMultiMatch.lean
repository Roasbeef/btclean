import BtcLean.Impl.ISA.RV64.CoreEvalMultiCopy
import BtcLean.Impl.ISA.RV64.CoreEvalMultiDrop
import BtcLean.Impl.ISA.RV64.CoreEvalMultiWalk

/-!
  # The middle of CHECKMULTISIG on RV64

  After the counts are known the handler copies the script code, removes the
  signatures from it for legacy scripts, and matches the signatures with the
  keys. With no signature it goes to the cleanup at once.

  Checked claims:
  * The handler reaches the cleanup with the answer of the reference in S0,
    or the error exit for a bad DER signature.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context SigVersion CheckContext)
open BtcLean.Script.Interpreter (matchSignatures_nil)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m : Memory} {cell old out table tx cache data : Word} {E : EvalCall}
  {mine more : List (Word × Nat)} {k j n i keys sigs room outCap cap : Nat}
  {code last : List UInt8} {rows : List StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The counts in the frame: the number of keys, the number of signatures
and the distance of the first signature from the top. -/
def countHeld (keys sigs : Nat) : List (Word × Nat × Word) :=
  [(120#64, 8, word keys), (128#64, 8, word sigs), (136#64, 8, word (keys + 3))]

theorem countHeld_fit : ∀ z ∈ slotsOf (countHeld keys sigs),
    (z.1 + 65776#64).toNat + z.2 ≤ 67520 :=
  (by decide : ∀ z ∈ [((120#64 : Word), 8), (128#64, 8), (136#64, 8)],
    (z.1 + 65776#64).toNat + z.2 ≤ 67520)

/-- During the removal of the signatures the frame also holds the saved
registers. -/
theorem countHeld_drop : ∀ z ∈ slotsOf (countHeld keys sigs ++ dropSpills E), ∀ o ∈ dropSlots,
    SlotsApart o z :=
  (by decide : ∀ z ∈ [((120#64 : Word), 8), (128#64, 8), (136#64, 8), (144#64, 8), (152#64, 8),
    (160#64, 8), (176#64, 8)], ∀ o ∈ dropSlots, SlotsApart o z)

/-- The registers are saved in the frame. -/
private theorem Middle.saved (mid : Middle H S first E (countHeld keys sigs) k data cap code [] m)
    (fixed : EvalFixed p H lib S base start cell E) {heap : Memory}
    (keep : Changes (spots E.sp [(144, 24), (176, 8)]) m heap)
    (cells : Cells heap E.sp (dropSpills E)) :
    Middle H S first E (countHeld keys sigs ++ dropSpills E) k data cap code [] heap := by
  have stored := mid.stores (os := [(144#64, 24), (176#64, 8)]) fixed keep (by decide) (by decide)
    (by decide) fun o mem z mem' => SlotsApart.spots ((by decide : ∀ o ∈ [((144#64 : Word), 24),
      (176#64, 8)], ∀ z ∈ [((120#64 : Word), 8), (128#64, 8), (136#64, 8)], SlotsApart o z)
        o mem z mem')
  exact stored.renew (List.forall_mem_append.mpr ⟨stored.cells, cells⟩)
    (by decide : ∀ z ∈ [((120#64 : Word), 8), (128#64, 8), (136#64, 8), (144#64, 8), (152#64, 8),
      (160#64, 8), (176#64, 8)], (z.1 + 65776#64).toNat + z.2 ≤ 67520)

/-- The walk uses the frame in another way. -/
private theorem Middle.walking
    (mid : Middle H S first E (countHeld keys sigs ++ dropSpills E) k data cap code [] m)
    (fixed : EvalFixed p H lib S base start cell E) {heap : Memory}
    (keep : Changes (spots E.sp [(144, 8), (152, 8), (160, 4)]) m heap)
    (cells : Cells heap E.sp (walkSpills E keys)) :
    Middle H S first E (walkHeld E keys (keys + 3) sigs) k data cap code [] heap := by
  have counts : Middle H S first E (countHeld keys sigs) k data cap code [] m :=
    mid.renew (fun v mem => mid.cells v (List.mem_append_left _ mem)) countHeld_fit
  have stored := counts.stores (os := [(144#64, 8), (152#64, 8), (160#64, 4)]) fixed keep
    (by decide) (by decide) (by decide) fun o mem z mem' => SlotsApart.spots ((by decide :
      ∀ o ∈ [((144#64 : Word), 8), (152#64, 8), (160#64, 4)], ∀ z ∈ [((120#64 : Word), 8),
        (128#64, 8), (136#64, 8)], SlotsApart o z) o mem z mem')
  refine stored.renew (List.forall_mem_cons.mpr ⟨stored.cells _ (.tail _ (.tail _ (.head _))),
    List.forall_mem_cons.mpr ⟨stored.cells _ (.tail _ (.head _)), cells⟩⟩)
    fun z mem => roundHeld_fit (key := 0) z (List.mem_cons_of_mem _ mem)

/-- The handler copies the script code and matches the signatures. -/
theorem matchPhase (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (checker : c.checker = ctx.spendChecker.signatureChecker none none)
    (ph : Phase p H lib S base start cell E mine (k + 402) first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (within : E.separator ≤ E.code.length) (few : keys ≤ 20) (good : sigs ≤ keys)
    (enough : keys + 3 + sigs ≤ rows.length)
    (counts : Cells first E.sp (countHeld keys sigs))
    (totalAt : readLE first (E.sp + 184#64) 4 = word (keys + 3 + sigs))
    (pc : u.pc = evalEntry + 10482) (mem : u.mem = first)
    (live : Regs (bodyLive E (out + word (24 * rows.length))) u.regs) (r13 : u.regs 13 = out)
    (r14 : u.regs 14 = out) (r16 : u.regs 16 = word sigs)
    (answer : ∀ ok, matched E.scriptCode c rows keys sigs = .ok ok → ∀ v d cap,
      v.pc = evalEntry + 11998 →
      Regs (cleanLive E (keys + 2 + sigs) ok out (out + word (24 * rows.length))) v.regs →
      Middle H S first E [] (k + 1) d cap (signedCode E.scriptCode c.sigVersion rows keys sigs) []
        v.mem → Served p lib post v)
    (refuse : matched E.scriptCode c rows keys sigs = .error .sigDer → ∀ d cap,
      Refused H lib post S first E (k + 1) d cap
        (signedCode E.scriptCode c.sigVersion rows keys sigs)) : Served p lib post u := by
  have fixed := ph.fixed
  have room' := ph.area
  refine copyPhase (k := k + 401) ph within pc mem live r13 r14 r16 counts countHeld_fit
    (by decide : ∀ z ∈ [((120#64 : Word), 8), (128#64, 8), (136#64, 8)], ∀ o ∈ copySlots,
      SlotsApart o z) fun v d cap pc live r13 r14 r16 mid => ?_
  obtain ⟨extra, budget⟩ : ∃ extra, 401 = 1 + extra + keys + 19 * sigs :=
    ⟨400 - keys - 19 * sigs, by omega⟩
  have total := (ph.slot mid.keeps (o := 184#64) (i := 4) (by decide)).trans totalAt
  have flagsAt := ph.constant mid.keeps (o := 56#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (56#64, 8, E.flags) ∈ E.cells)
  have policy : 65536#64 &&& E.flags = 0 := by
    rw [spend.flagsArg, BitVec.and_comm]
    exact (X86.Eval.Consensus.masks c.flags).1
  have codeSmall : slack E.scriptCode.length ≤ heapLimit := by
    have := fixed.short ph.notTap
    have : E.scriptCode.length = E.code.length - E.separator := List.length_drop
    unfold slack heapLimit
    omega
  have short : (signedCode E.scriptCode c.sigVersion rows keys sigs).length < 2 ^ 30 := by
    refine lt_of_le_of_lt signedCode_length ?_
    unfold slack heapLimit at codeSmall
    omega
  obtain ⟨head, end_⟩ := ph.header mid.keeps
  obtain ⟨pc0, r, m0⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨t, path, state⟩ := dropStart (ph.linked mid.work) room' live r14 r13 r16
    (mid.cells _ (.tail _ (.head _))) (mid.cells _ (.head _)) flagsAt policy few good
  refine .code path ?_
  by_cases none : sigs = 0
  · rw [ite_eq_left none] at state
    obtain ⟨pc, mem, live⟩ := state
    obtain ⟨pc1, r1, m1⟩ := t
    dsimp only at *
    subst pc mem
    obtain ⟨w, path2, pc, mem, live⟩ := cleanEnter (ph.linked mid.work) room' live total (by omega)
      (by omega) ph.readVec fixed.vecEven head end_
    refine .code path2 (answer true ?_ w d cap pc ?_ ?_)
    · simp only [matched, signatures, none, List.take_zero, matchSignatures_nil]
    · rwa [show keys + 3 + sigs - 1 = keys + 2 + sigs by omega] at live
    · rw [mem]
      simp only [signedCode, signatures, none, List.take_zero, List.foldl_nil]
      exact ((show k + 401 = k + 1 + 400 by omega) ▸ mid.forget).fewer
  rw [ite_eq_right none] at state
  obtain ⟨pc, r14, r15, live, keep, cells⟩ := state
  have length : (signatures rows keys sigs).length = sigs := signatures_length (by omega)
  have length2 : (pubkeys rows keys).length = keys := pubkeys_length (by omega)
  have some : signatures rows keys sigs ≠ [] := by
    rw [← List.length_pos_iff, length]
    omega
  refine dropLoop (k := k + 1 + extra + keys) ph spend countHeld_drop (signatures rows keys sigs)
    (e := keys + 3) some (by
      have mid := mid.saved fixed keep cells
      rwa [show k + 401 = k + 1 + extra + keys + 19 * (signatures rows keys sigs).length by
        rw [length]; omega] at mid) codeSmall pc (by rw [length]; exact live) r14 r15 (by omega)
      (by rw [length]; omega) (fun i lt => signatures_get (by omega) lt)
      fun v d cap pc live r14 r15 mid => ?_
  obtain ⟨pc0, r2, m2⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc, live, s14, s15, keep2, cells2⟩ := walkStart (ph.linked mid.work) room' live
    (fun v mem => mid.cells v (List.mem_append_right _ mem)) (mid.cells _ (.head _)) few
  refine .code path2 ?_
  refine walkLoop (k := k + 1 + extra) (total := keys + 3 + sigs) (keys := keys) sha secp faithful
    checker ph spend short totalAt (by omega) (by omega) few (pubkeys rows keys)
    (signatures rows keys sigs) (a := keys + 3) (b := 2) some (by rw [length, length2]; exact good)
    (by rw [length, length2]; exact mid.walking fixed keep2 cells2) pc live (s14.trans r14)
    (s15.trans r15) (by omega) (by omega) (by rw [length2]; omega) (by rw [length]; omega)
    (fun i lt => ⟨by omega, signatures_get (by omega) lt⟩)
    (fun i lt => ⟨by omega, pubkeys_get (by omega) lt⟩) ?_
  rw [resume_enough (by rw [length, length2]; exact good)]
  exact ⟨fun ok eq v pc live mid => answer ok eq v d cap pc
      (by rwa [show keys + 3 + sigs - 1 = keys + 2 + sigs by omega] at live) mid.fewer,
    fun eq v b pc live status mid => refuse eq d cap v b pc live status mid.fewer⟩

end BtcLean.Impl.ISA.RV64.CoreEval.Multi

import BtcLean.Impl.ISA.X86.BaseVerifyCall
import BtcLean.Impl.ISA.X86.DeletionBlocks
import BtcLean.Impl.ISA.X86.ExecuteVerifierOutput
import BtcLean.Impl.ISA.X86.ExecuteVerifierView
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.LegacyModes
import BtcLean.Impl.ISA.X86.ParserInputs
import BtcLean.Impl.ISA.X86.ScriptAt

/-!
  # The blocks of ParseBaseSigVerifier on x86-64

  The routine calls the parser. After success it takes the script code from
  the engine and fills the record of the verifier in the frame of its caller.
  After an error the record is zero.

  Checked claims:
  * The routine passes its own arguments to the parser.
  * The record holds the engine, the slices, the script code after the last
    separator, and the hash type.
-/

namespace BtcLean.Impl.ISA.X86.SigParse.Verifier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (guarded_offset word word_sub)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64ParseBaseSigVerifierBase

/-- The frame of the routine. Above it lie the record of 112 bytes that the
routine returns, and its seven argument slots. -/
abbrev layout : Layout := ⟨64, 168⟩

/-- The words that the routine saves before its call. -/
abbrev saved (q : Args) (sig key : List UInt8) (link : Word) : Fields :=
  [(184, 8, q.key), (192, 8, word key.length), (200, 8, q.keyCap), (208, 8, q.sig),
    (216, 8, word sig.length), (224, 8, q.sigCap), (232, 8, q.vm), (64, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Args} {flags : Script.Flags}
  {sig key script : List UInt8} {cur : Cursor}

/-- The routine saves its arguments, clears the record and calls the
parser. -/
theorem begin (h : Kept p H layout sp g depth I start first [(64, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigVerifier)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 64) g s) (args : q.At key sig s.regs) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved q sig key link) 0 m ∧
      Enters btcdAMD64ParseBaseSigAndPubkeyBase (here + 118) sp g m u ∧ q.At key sig u.regs := by
  obtain ⟨a0, a3, a1, a7, a6, a8, a9⟩ := args
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 64) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 64).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 64 - 8 = sp + word 56 := by rw [word, word]; bv_decide
  have down : sp + word 56 - 56 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 56 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h [(64, 8, link)]
  x86_block text
  simp only [zero_add_word, down, a9]
  go_put user code h text 232 8 (q.vm) rfl
  go_step text run [a8]
  go_put user code h text 224 8 (q.sigCap) rfl
  go_step text run [a6]
  go_put user code h text 216 8 (word sig.length) rfl
  go_step text run [a7]
  go_put user code h text 208 8 (q.sig) rfl
  go_step text run [a1]
  go_put user code h text 200 8 (q.keyCap) rfl
  go_step text run [a3]
  go_put user code h text 192 8 (word key.length) rfl
  go_step text run [a0]
  go_put user code h text 184 8 (q.key) rfl
  go_wipe user code h text run 72 80 []
  go_wipe user code h text run 88 96 []
  go_wipe user code h text run 104 112 []
  go_wipe user code h text run 120 128 []
  go_wipe user code h text run 136 144 []
  go_wipe user code h text run 152 160 []
  go_wipe user code h text run 168 176 []
  go_step text run []
  go_forget h (saved q sig key link)
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, a0, a3, a1, a7, a6, a8, a9⟩

/-- The routine looks at the tag of the returned error. -/
theorem branch (h : Kept p H layout sp g depth I start first (saved q sig key link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigVerifier))
    (run : Runs (here + 118) sp g s) :
    CheckedArrives p s fun u => Runs (here + if s.regs 3 = 0 then 127 else 423) sp g u ∧
      u.regs = s.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  by_cases none : s.regs 3 = 0
  · rw [ite_eq_right (by simp [none]), ite_eq_left none]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
      rfl⟩
  rw [ite_eq_left (by simpa using none), ite_eq_right none]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl⟩

/-- The routine takes the script code from the engine. -/
theorem select (h : Kept p H layout sp g depth I start first (saved q sig key link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigVerifier)) (user : Canonical p)
    (run : Runs (here + 127) sp g s)
    (inputs : Inputs p H ⟨sp, depth, layout.top⟩ s.mem q flags sig key)
    (scriptAt : ScriptAt p H ⟨sp, depth, layout.top⟩ s.mem q.vm cur script)
    (fits : cur.Fits script) :
    CheckedArrives p s fun u => Runs (here + 252) sp g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 1 = q.vm ∧ u.regs 2 = cur.src ∧
      u.regs 7 = word (script.length - cur.sep) ∧ u.regs 11 = word (cur.cap - cur.sep) ∧
      u.regs 6 = word sig.length ∧ u.regs 10 = word (sig.length - 1) ∧ u.regs 8 = q.sigCap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have shift (k : Word) : q.vm + 128 + k = q.vm + (128 + k) := BitVec.add_assoc _ _ _
  have reach (off : Nat) (small : off + 8 ≤ 48) := user.read (scriptAt.fields.1.field off 8 small)
  have f1 : readLE s.mem (q.vm + 136) 8 = word cur.count := scriptAt.table.2 ▸ by rw [shift]; rfl
  have f2 : readLE s.mem (q.vm + 152) 8 = word cur.index := scriptAt.place.1 ▸ by rw [shift]; rfl
  have f3 : readLE s.mem (q.vm + 168) 8 = word cur.sep := scriptAt.place.2 ▸ by rw [shift]; rfl
  have r0 : UserSpan p.readable (q.vm + 128) 8 := by simpa using reach 0 (by decide)
  have r1 : UserSpan p.readable (q.vm + 136) 8 := by
    have r := reach 8 (by decide)
    rwa [shift] at r
  have r2 : UserSpan p.readable (q.vm + 152) 8 := by
    have r := reach 24 (by decide)
    rwa [shift] at r
  have r3 : UserSpan p.readable (q.vm + 168) 8 := by
    have r := reach 40 (by decide)
    rwa [shift] at r
  have inside := fits.inside
  go_step text run [known% h 232 8 (q.vm), f1, f2]
  refine ⟨h.get user 232 8 (by decide), r1, r2, ?_⟩
  rw [ite_eq_right (below_words inside.1 inside.2)]
  have row : (word cur.index + word cur.index <<< 1) <<< 3 = word cur.index * 24 := by
    generalize word cur.index = i
    bv_decide
  have step (k : Word) : cur.record + k = cur.table + (word cur.index * 24 + k) :=
    BitVec.add_assoc _ _ _
  have g1 : readLE s.mem (cur.table + word cur.index * 24) 8 = cur.text := scriptAt.slice.1
  have g2 : readLE s.mem (cur.table + (word cur.index * 24 + 8)) 8 = word script.length :=
    step 8 ▸ scriptAt.slice.2.1
  have g3 : readLE s.mem (cur.table + (word cur.index * 24 + 16)) 8 = word cur.cap :=
    step 16 ▸ scriptAt.slice.2.2
  have entry (off : Nat) (small : off + 8 ≤ 24) := user.read (scriptAt.span.1.field off 8 small)
  have e1 : UserSpan p.readable (cur.table + word cur.index * 24) 8 := by
    have r := entry 0 (by decide)
    rwa [show cur.record + BitVec.ofNat 64 0 = cur.record from BitVec.add_zero _] at r
  have e2 : UserSpan p.readable (cur.table + (word cur.index * 24 + 8)) 8 :=
    step 8 ▸ entry 8 (by decide)
  have e3 : UserSpan p.readable (cur.table + (word cur.index * 24 + 16)) 8 :=
    step 16 ▸ entry 16 (by decide)
  have cut := fits.cut
  have room := fits.room
  go_step text run [scriptAt.table.1, f3, row, g1, g2, g3]
  refine ⟨r0, e2, r3, e1, e3, ?_⟩
  rw [ite_eq_right (by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega)]
  go_step text run [known% h 216 8 (word sig.length), known% h 224 8 (q.sigCap)]
  have less := word_pred inputs.filled
  have some' := inputs.sigAt.room
  have few := inputs.short.2
  refine ⟨h.get user 216 8 (by decide), h.get user 224 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [less, word, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega)]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl, ?_, word_sub cut, word_sub (cut.trans room.1), rfl, less, rfl⟩
  change ((-(word cur.cap - word cur.sep)).sshiftRight 63 &&& word cur.sep) + cur.text = cur.src
  rw [word_sub (cut.trans room.1), BitVec.and_comm, guarded_offset _ (by omega), Cursor.src]
  by_cases full : cur.sep = cur.cap
  · rw [ite_eq_left (by omega), ite_eq_left full]
    exact BitVec.zero_add _
  rw [ite_eq_right (by omega), ite_eq_right full]
  exact BitVec.add_comm _ _

/-- An address in the record, seen from the word below the frame. -/
theorem place (a b : Word) (gap : a = b + 80) : sp - 8 + a = sp + word 72 + b := by
  subst gap
  rw [word]
  bv_decide

/-- The routine fills the record or leaves it zero, and returns. -/
theorem finish {ok : Bool}
    (h : Kept p H layout sp g depth I start first (saved q sig key link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigVerifier)) (user : Canonical p)
    (deep : 8 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + if ok then 252 else 423) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 72) g u ∧
      Kept p H layout sp g depth I start first [(64, 8, link)] cost u.mem ∧
      u.regs 0 = (if ok then 0 else s.regs 3) ∧ u.regs 3 = (if ok then 0 else s.regs 1) ∧
      u.mem = Execute.recordResult s.mem (sp - 8) s.regs ok := by
  have up : sp - 8 + 8 = sp := BitVec.sub_add_cancel _ _
  have write : UserSpan p.writable (sp - 8) 192 :=
    user.write (h.frame.held.low (k := 8) (n := 192) h.frame.held.write deep
      (show 192 ≤ 8 + 240 by decide))
  have read : UserSpan p.readable (sp - 8) 248 :=
    user.read (h.frame.held.low (k := 8) (n := 248) h.frame.held.read deep
      (show 248 ≤ 8 + 240 by decide))
  obtain ⟨t, path, pc, stack, thread, _, lo, hi, mem_, keep⟩ :=
    Execute.makeResult (sp := sp - 8) ok (code.now h.frame) code.1 run.pc (run.stack.trans up.symm)
      write read run.low run.high
  have here_ : s.pc.toNat < 2 ^ 47 := by
    rw [run.pc]
    cases ok <;> decide
  have framed := Execute.recordFramed s.mem (sp - 8) s.regs ok
  rw [← mem_, place 80 0 rfl, add_zero_word] at framed
  have k := (h.wrote (k := 0) (rs := [(72, 112)]) (.framed framed (.head _)) (Nat.zero_le _)
    (fun w mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .inr ⟨_, .head _, .refl _⟩) (of_decide_eq_true rfl) (by decide)).forget
    (l' := [(64, 8, link)]) (by
      intro q mem
      obtain rfl := List.mem_singleton.mp mem
      field_mem)
  have run : Runs (here + if ok then 413 else 462) sp g t :=
    ⟨pc, stack.trans up, thread.trans run.thread, lo, hi⟩
  refine arrives_bind ⟨here_, t, path, rfl⟩ fun u same => ?_
  subst same
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE t.mem (sp + 64#64) 8 = link := k.holds (64, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  cases ok
  · go_step text run [link', (keep rfl).1, (keep rfl).2]
    exact ⟨k.get user 56 8 (by decide), k.get user 64 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, k, trivial, trivial, mem_⟩
  go_step text run [link']
  exact ⟨k.get user 56 8 (by decide), k.get user 64 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, k, mem_⟩

/-- The verifier that the routine builds. -/
def made (q : Args) (cur : Cursor) : BaseVerify.Call :=
  ⟨q.vm, q.sig, q.sig, q.sigCap, q.key, q.keyCap, cur.src, cur.cap - cur.sep⟩

/-- The filled record holds this verifier. -/
theorem filled {method : UInt8}
    (h : Kept p H layout sp g depth I start first (saved q sig key link) cost s.mem)
    (r0 : s.regs 0 = (Legacy.kindOf method).zeroExtend 64) (r1 : s.regs 1 = q.vm)
    (r2 : s.regs 2 = cur.src) (r7 : s.regs 7 = word (script.length - cur.sep))
    (r11 : s.regs 11 = word (cur.cap - cur.sep)) (r6 : s.regs 6 = word sig.length)
    (r10 : s.regs 10 = word (sig.length - 1)) (r8 : s.regs 8 = q.sigCap) :
    Holds (Execute.recordResult s.mem (sp - 8) s.regs true) (sp + word 72)
      ((made q cur).fields (script.drop cur.sep) sig key method) := by
  have arg (a : Word) (off : Nat) (x : Word) (gap : a = word off + 8)
      (mem : (off, 8, x) ∈ saved q sig key link) : readLE s.mem (sp - 8 + a) 8 = x := by
    subst gap
    have eq : sp - 8 + (word off + 8) = sp + word off := by
      generalize word off = o
      bv_decide
    rw [eq]
    exact h.holds (off, 8, x) mem
  have words := Execute.recordWords s.mem (sp - 8) s.regs
  simp only [place 80 0 rfl, place 88 8 rfl, place 96 16 rfl, place 104 24 rfl, place 112 32 rfl,
    place 120 40 rfl, place 128 48 rfl, place 136 56 rfl, place 144 64 rfl, place 152 72 rfl,
    place 160 80 rfl, place 168 88 rfl, place 176 96 rfl, place 184 104 rfl,
    arg 216 208 (q.sig) rfl (by field_mem), arg 192 184 (q.key) rfl (by field_mem),
    arg 200 192 (word key.length) rfl (by field_mem),
    arg 208 200 (q.keyCap) rfl (by field_mem), r0, r1, r2, r6, r7, r8, r10, r11] at words
  obtain ⟨w0, w1, w2, _, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := words
  intro f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w0
  · exact w1
  · exact w2
  · exact w4
  · rw [List.length_dropLast]
    exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · rw [List.length_drop]
    exact w11
  · exact w12
  have wide (m : Memory) (a : Word) :
      readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
    simp only [readLE]
    bv_decide
  refine (wide _ _).trans ?_
  change ((readLE _ (sp + word 72 + 104) 4).truncate 32).zeroExtend 64 = _
  rw [w13, low_half]

end BtcLean.Impl.ISA.X86.SigParse.Verifier

import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.LegacyModes
import BtcLean.Impl.ISA.X86.ParserInputs
import BtcLean.Impl.ISA.X86.ParserNeeds

/-!
  # The blocks of ParseBaseSigAndPubkey on x86-64

  The routine takes the hash type off the signature and calls the two encoding
  checks and the two parsers. Each block ends at the next call or at a return.

  Checked claims:
  * Each block passes the arguments of its call.
  * The blocks after the calls return the hash type or the error.
-/

namespace BtcLean.Impl.ISA.X86.SigParse.Parser

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_loaded flagWord_tests)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64ParseBaseSigAndPubkeyBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨80, 56⟩

/-- The words that the routine saves before its calls. -/
abbrev saved (q : Args) (sig key : List UInt8) (kind : BitVec 32) (link : Word) : Fields :=
  [(36, 4, kind.zeroExtend 64), (40, 8, word (sig.length - 1)), (88, 8, q.key),
    (96, 8, word key.length), (104, 8, q.keyCap), (112, 8, q.sig), (128, 8, q.sigCap),
    (136, 8, q.vm), (80, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Args} {flags : Script.Flags} {sig key : List UInt8}
  {kind : BitVec 32}

/-- The length without the last byte. -/
theorem word_pred {n : Nat} (some : 0 < n) : word n + -1 = word (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt some
  rw [word, word, Nat.zero_add, Nat.add_sub_cancel, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 k = w
  bv_decide

/-- The routine saves its arguments and asks for the check of the signature. -/
theorem begin (h : Kept p H layout sp g depth I start first [(80, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 80) g s) (args : q.At key sig s.regs)
    (inputs : Inputs p H ⟨sp, depth, layout.top⟩ first q flags sig key) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        (saved q sig key (Legacy.kindOf (sig.getLast (List.ne_nil_of_length_pos inputs.filled)))
          link) 0 m ∧
      Enters btcdAMD64CheckSignatureEncodingBase (here + 269) sp g m u ∧ u.regs 0 = q.vm ∧
      u.regs 3 = q.sig ∧ u.regs 1 = word (sig.length - 1) := by
  obtain ⟨a0, a3, a1, a7, a6, a8, a9⟩ := args
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 80) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 80).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 80 - 8 = sp + word 72 := by rw [word, word]; bv_decide
  have down : sp + word 72 - 72 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 72 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, a0]
  go_put user code h text 88 8 (q.key) rfl
  go_step text run [a7]
  go_put user code h text 112 8 (q.sig) rfl
  have filled := inputs.filled
  have few := inputs.short.2
  have less := word_pred filled
  go_step text run [a6, less]
  have more := above_words (a := sig.length) (b := sig.length - 1) (by omega) (by omega)
  rw [ite_eq_right more]
  go_forget h [(80, 8, link)]
  go_step text run [a9]
  go_put user code h text 136 8 (q.vm) rfl
  go_step text run [less]
  go_put user code h text 40 8 (word (sig.length - 1)) rfl
  go_step text run [a8]
  go_put user code h text 128 8 (q.sigCap) rfl
  go_step text run [a7]
  go_put user code h text 112 8 (q.sig) rfl
  go_step text run [a3]
  go_put user code h text 96 8 (word key.length) rfl
  go_step text run [a1]
  go_put user code h text 104 8 (q.keyCap) rfl
  go_step text run [a0]
  go_put user code h text 88 8 (q.key) rfl
  have place : word sig.length + (q.sig + -1) = q.sig + word (sig.length - 1) := by
    rw [← less]
    ac_rfl
  have sigAt : Source p H ⟨sp, depth, layout.top⟩ first q.sig sig.length :=
    Reads.source inputs.sigAt.span
  have v1 {m l} (h : Kept p H layout sp g depth I start first l 0 m) :
      readLE m q.vm 4 = flagWord flags := by
    have value := h.load inputs.flagsAt.1 0 4 (by decide)
    rw [BitVec.add_zero] at value
    exact value.trans inputs.flagsAt.2
  have v2 {m l} (h : Kept p H layout sp g depth I start first l 0 m) :
      readLE m (q.sig + word (sig.length - 1)) 1 = (Legacy.kindOf
        (sig.getLast (List.ne_nil_of_length_pos filled))).zeroExtend 64 := by
    rw [readByte, h.same sigAt _ (by omega), inputs.sigAt.bytes _ (by omega),
      List.getLast_eq_getElem]
    simp
  go_step text run [a9, a7, a6, place, v1 h, v2 h]
  refine ⟨user.read inputs.flagsAt.1.1, (user.read sigAt.1).field _ 1 (by omega), ?_⟩
  go_half user code h text 36 (Legacy.kindOf (sig.getLast (List.ne_nil_of_length_pos filled)))
  go_step text run [flagWord_loaded, (flagWord_tests flags).2.2.1]
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run [a9, a7]
  go_forget h (saved q sig key
    (Legacy.kindOf (sig.getLast (List.ne_nil_of_length_pos inputs.filled))) link)
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- After an error of the first check the routine returns it. -/
theorem fail {l : Fields} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (known : (80, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 269) sp g s)
    (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = 0 ∧
      u.regs 3 = s.regs 0 ∧ u.regs 1 = s.regs 3 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 80#64) 8 = link := h.holds (80, 8, link) known
  go_step text run [link']
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [link']
  exact ⟨h.get user 72 8 (by decide), h.get user 80 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- The routine asks for the check of the key. -/
theorem second (h : Kept p H layout sp g depth I start first (saved q sig key kind link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 269) sp g s) (good : s.regs 0 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64CheckPubKeyEncodingBase (here + 306) sp g s.mem u ∧
      u.regs 0 = q.vm ∧ u.regs 1 = word key.length := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 136 8 (q.vm), known% h 88 8 (q.key), known% h 96 8 (word key.length),
    known% h 104 8 (q.keyCap)]
  exact ⟨h.get user 136 8 (by decide), h.get user 88 8 (by decide),
    h.get user 96 8 (by decide), h.get user 104 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The routine asks whether the key parses. -/
theorem third (h : Kept p H layout sp g depth I start first (saved q sig key kind link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 306) sp g s) (good : s.regs 0 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64ECDSAPubKeyParsesBase (here + 331) sp g s.mem u ∧
      u.regs 0 = q.key ∧ u.regs 3 = word key.length ∧ u.regs 1 = q.keyCap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 88 8 (q.key), known% h 96 8 (word key.length),
    known% h 104 8 (q.keyCap)]
  exact ⟨h.get user 88 8 (by decide), h.get user 96 8 (by decide),
    h.get user 104 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The routine asks whether the signature parses. -/
theorem fourth (h : Kept p H layout sp g depth I start first (saved q sig key kind link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 331) sp g s) (good : (s.regs 0).truncate 8 = 1#8) :
    CheckedArrives p s fun u => Enters btcdAMD64ECDSASignatureParsesBase (here + 358) sp g s.mem u ∧
      u.regs 0 = q.sig ∧ u.regs 3 = word (sig.length - 1) ∧ u.regs 1 = q.sigCap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 112 8 (q.sig), known% h 40 8 (word (sig.length - 1)),
    known% h 128 8 (q.sigCap)]
  exact ⟨h.get user 112 8 (by decide), h.get user 40 8 (by decide),
    h.get user 128 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The two linked words of the error that reports a failed parse. The code
addresses them relative to its own place. -/
theorem parse_error {a b : Word} {l : Fields}
    (h : Kept p H layout sp g depth I start first l cost s.mem) (user : Canonical p)
    (error : Constant p I start (btcdAMD64ErrECDSAParseBase, btcdAMD64ErrECDSAParse))
    (fst : a = btcdAMD64ErrECDSAParseBase + 0#64) (snd : b = btcdAMD64ErrECDSAParseBase + 8#64) :
    UserSpan p.readable a 8 ∧ UserSpan p.readable b 8 ∧
      readLE s.mem a 8 = btcdAMD64ErrorStringITabBase ∧
      readLE s.mem b 8 = btcdAMD64ECDSAParseErrorBase := by
  subst fst snd
  have words := Btcd.RiscV.Text.readText (by decide +kernel) (error.now h.frame)
  have span := user.read error.1
  exact ⟨span.field 0 8 (by decide), span.field 8 8 (by decide),
    (words 0 8 (by decide)).trans (by decide +kernel),
    (words 8 8 (by decide)).trans (by decide +kernel)⟩

/-- The key does not parse. -/
theorem no_key (h : Kept p H layout sp g depth I start first (saved q sig key kind link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (error : Constant p I start (btcdAMD64ErrECDSAParseBase, btcdAMD64ErrECDSAParse))
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 331) sp g s)
    (bad : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧
      u.regs 3 = btcdAMD64ErrorStringITabBase ∧ u.regs 1 = btcdAMD64ECDSAParseErrorBase ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 80#64) 8 = link := h.holds (80, 8, link) (by field_mem)
  obtain ⟨r1, r2, v1, v2⟩ := parse_error (a := here + 8383696#64) (b := here + 8383704#64) h user
    error (by decide) (by decide)
  go_step text run [bad]
  rw [ite_eq_left (by decide)]
  go_step text run [link', v1, v2]
  exact ⟨r1, r2, h.get user 72 8 (by decide), h.get user 80 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial, trivial⟩

/-- The routine returns the answer of the signature parser. -/
theorem answer {ok : Bool}
    (h : Kept p H layout sp g depth I start first (saved q sig key kind link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ParseBaseSigAndPubkey)) (user : Canonical p)
    (error : Constant p I start (btcdAMD64ErrECDSAParseBase, btcdAMD64ErrECDSAParse))
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 358) sp g s)
    (bit : (s.regs 0).truncate 8 = (if ok then 1 else 0 : BitVec 8)) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧
      (ok = true → u.regs 0 = kind.zeroExtend 64) ∧
      u.regs 3 = (if ok then 0 else btcdAMD64ErrorStringITabBase) ∧
      u.regs 1 = (if ok then 0 else btcdAMD64ECDSAParseErrorBase) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 80#64) 8 = link := h.holds (80, 8, link) (by field_mem)
  obtain ⟨r1, r2, v1, v2⟩ := parse_error (a := here + 8383696#64) (b := here + 8383704#64) h user
    error (by decide) (by decide)
  cases ok
  · go_step text run [bit]
    rw [ite_eq_left (by decide)]
    go_step text run [link', v1, v2]
    exact ⟨r1, r2, h.get user 72 8 (by decide), h.get user 80 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, nofun, trivial, trivial⟩
  go_step text run [bit]
  rw [ite_eq_right (by decide)]
  go_step text run [link', known% h 36 4 (kind.zeroExtend 64)]
  exact ⟨h.get user 36 4 (by decide), h.get user 72 8 (by decide), h.get user 80 8 (by decide),
    canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩, fun _ => by simp⟩

end BtcLean.Impl.ISA.X86.SigParse.Parser

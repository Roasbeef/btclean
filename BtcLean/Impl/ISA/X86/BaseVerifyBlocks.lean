import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.X86.BaseVerifyCall
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The blocks of baseSigVerifier.Verify on x86-64

  Checked claims:
  * The method passes the script code and the signature to removeSignature.
  * It passes the result with the hash type, the transaction and the index of
    the engine to calcSignatureHash.
  * It passes the key, the signature without its hash type and the digest to
    CheckSignature.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64BaseSigVerifierVerifyBase

/-- The frame of the method and its argument slot. -/
abbrev layout : Layout := ⟨160, 8⟩

variable {p : Permissions} {H : GoHeap} {sp g link ptr : Word} {depth index cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State} {c : Call}
  {code sig key : List UInt8} {method : UInt8}

/-- The method passes the script code and the signature on. -/
theorem remove (h : Kept p H layout sp g depth I start first [(160, 8, link)] 0 s.mem)
    (text_ : Linked p I start (here, btcdAMD64BaseSigVerifierVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 160) g s) (at_ : s.regs 0 = ptr)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 112)
    (holds : Holds first ptr (c.fields code sig key method)) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start first [(168, 8, ptr), (160, 8, link)] 0 q ∧
      Enters btcdAMD64RemoveSignatureBase (here + 69) sp g q u ∧ u.regs 0 = c.src ∧
      u.regs 3 = word code.length ∧ u.regs 1 = word c.cap ∧ u.regs 7 = c.sig ∧
      u.regs 6 = word sig.length := by
  have ex := text_.1
  have text := text_.now h.frame
  have guard := h.guard (k := 128) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 160 + -32).toNat := by
    rw [show sp + word 160 + -32 = sp + word 128 by rw [word, word]; bv_decide, guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 160 - 8 = sp + word 152 := by rw [word, word]; bv_decide
  have down : sp + word 152 - 152 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user text_ 152 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, at_]
  go_put user text_ h text 168 8 ptr rfl
  go_forget h [(168, 8, ptr), (160, 8, link)]
  have v1 : readLE _ (ptr + 80) 8 = c.src := (h.load source 80 8 (by decide)).trans
    (holds (80, 8, c.src) (by field_mem))
  have v2 : readLE _ (ptr + 88) 8 = word code.length := (h.load source 88 8 (by decide)).trans
    (holds (88, 8, word code.length) (by field_mem))
  have v3 : readLE _ (ptr + 96) 8 = word c.cap := (h.load source 96 8 (by decide)).trans
    (holds (96, 8, word c.cap) (by field_mem))
  have v4 : readLE _ (ptr + 8) 8 = c.sig := (h.load source 8 8 (by decide)).trans
    (holds (8, 8, c.sig) (by field_mem))
  have v5 : readLE _ (ptr + 16) 8 = word sig.length := (h.load source 16 8 (by decide)).trans
    (holds (16, 8, word sig.length) (by field_mem))
  have may (off : Nat) (fits : off + 8 ≤ 112) := user.read (source.1.field off 8 fits)
  go_step text run [at_, v1, v2, v3, v4, v5]
  exact ⟨may 80 (by decide), may 88 (by decide), may 96 (by decide), may 8 (by decide),
    may 16 (by decide), may 24 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    _, h, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl,
    rfl⟩

/-- The method asks for the signature hash. -/
theorem digest (h : Kept p H layout sp g depth I start first [(168, 8, ptr), (160, 8, link)] cost
      s.mem)
    (text_ : Linked p I start (here, btcdAMD64BaseSigVerifierVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 69) sp g s)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 112)
    (holds : Holds first ptr (c.fields code sig key method))
    (engine : Source p H ⟨sp, depth, layout.top⟩ first (c.vm + 72) 8)
    (indexAt : readLE first (c.vm + 72) 8 = word index) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64CalcSignatureHashBase (here + 101) sp g s.mem u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
      (u.regs 7).truncate 32 = Legacy.kindOf method ∧ u.regs 6 = c.vm + 8 ∧
      u.regs 8 = word index := by
  have ex := text_.1
  have text := text_.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have v0 : readLE s.mem (sp + 168) 8 = ptr := h.holds (168, 8, ptr) (by field_mem)
  have v1 : readLE s.mem (ptr + 104) 4 = (Legacy.kindOf method).zeroExtend 64 :=
    (h.load source 104 4 (by decide)).trans (holds (104, 4, _) (by field_mem))
  have v2 : readLE s.mem ptr 8 = c.vm := by
    have value := (h.load source 0 8 (by decide)).trans (holds (0, 8, c.vm) (.head _))
    rwa [BitVec.add_zero] at value
  have v3 : readLE s.mem (c.vm + 72) 8 = word index := by
    have value := h.load engine 0 8 (by decide)
    rw [BitVec.add_zero] at value
    exact value.trans indexAt
  have may (off k : Nat) (fits : off + k ≤ 112) := user.read (source.1.field off k fits)
  go_step text run [v0, v1, v2, v3]
  exact ⟨h.get user 168 8 (by decide), may 104 4 (by decide),
    by simpa using may 0 8 (by decide), user.read engine.1, h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    by simp [put_apply], rfl, rfl⟩

/-- The method fills the record and asks for the signature check. -/
theorem submit (h : Kept p H layout sp g depth I start first [(168, 8, ptr), (160, 8, link)] cost
      s.mem)
    (text_ : Linked p I start (here, btcdAMD64BaseSigVerifierVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 101) sp g s)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 112)
    (holds : Holds first ptr (c.fields code sig key method))
    (engine : Source p H ⟨sp, depth, layout.top⟩ first (c.vm + 88) 8)
    (len : s.regs 3 = 32) (room : s.regs 1 = 32) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start first
        [(48, 1, 0), (56, 8, c.key), (64, 8, word key.length), (72, 8, c.keyCap), (80, 8, c.der),
          (88, 8, word sig.dropLast.length), (96, 8, c.derCap), (104, 8, c.der),
          (112, 8, word sig.dropLast.length), (120, 8, c.derCap), (128, 8, s.regs 0),
          (136, 8, 32), (144, 8, 32), (160, 8, link)] cost q ∧
      Enters btcdAMD64CheckSignatureBase (here + 269) sp g q u ∧
      u.regs 0 = readLE first (c.vm + 88) 8 ∧ u.regs 3 = sp + 48 := by
  have ex := text_.1
  have text := text_.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user text_ h text run 48 56 [(48, 1)]
  go_wipe user text_ h text run 64 72 []
  go_wipe user text_ h text run 80 88 []
  go_wipe user text_ h text run 96 104 []
  go_wipe user text_ h text run 112 120 []
  go_wipe user text_ h text run 128 136 []
  go_wipe user text_ h text run 136 144 []
  have field {q : Memory} {l : Fields} (h : Kept p H layout sp g depth I start first l cost q)
      (off : Nat) (x : Word) (mem : (off, 8, x) ∈ c.fields code sig key method)
      (fits : off + 8 ≤ 112) : readLE q (ptr + BitVec.ofNat 64 off) 8 = x :=
    (h.load source off 8 fits).trans (holds (off, 8, x) mem)
  have k1 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 56) 8 = c.key := field h 56 _ (by field_mem) (by decide)
  have k2 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 64) 8 = word key.length := field h 64 _ (by field_mem) (by decide)
  have k3 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 72) 8 = c.keyCap := field h 72 _ (by field_mem) (by decide)
  have d1 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 32) 8 = c.der := field h 32 _ (by field_mem) (by decide)
  have d2 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 40) 8 = word sig.dropLast.length := field h 40 _ (by field_mem) (by decide)
  have d3 {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (ptr + 48) 8 = c.derCap := field h 48 _ (by field_mem) (by decide)
  have vm {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q ptr 8 = c.vm := by
    have value := field h 0 c.vm (.head _) (by decide)
    rwa [BitVec.add_zero] at value
  have off {q l} (h : Kept p H layout sp g depth I start first l cost q) :
      readLE q (c.vm + 88) 8 = readLE first (c.vm + 88) 8 := by
    have value := h.load engine 0 8 (by decide)
    rwa [BitVec.add_zero] at value
  have may (off : Nat) (fits : off + 8 ≤ 112) := user.read (source.1.field off 8 fits)
  go_step text 161 run [known% h 168 8 ptr, k1 h, k2 h, k3 h]
  refine ⟨h.get user 168 8 (by decide), may 56 (by decide), may 64 (by decide), may 72 (by decide),
    ?_⟩
  go_store user text_ h text run 64 8 (word key.length) rfl
  go_store user text_ h text run 72 8 c.keyCap rfl
  go_store user text_ h text run 56 8 c.key rfl
  go_step text 188 run [d1 h, d2 h, d3 h]
  refine ⟨may 32 (by decide), may 40 (by decide), may 48 (by decide), ?_⟩
  go_store user text_ h text run 88 8 (word sig.dropLast.length) rfl
  go_store user text_ h text run 96 8 c.derCap rfl
  go_store user text_ h text run 80 8 c.der rfl
  go_step text 215 run [d1 h, d2 h, d3 h]
  refine ⟨may 32 (by decide), may 40 (by decide), may 48 (by decide), ?_⟩
  go_store user text_ h text run 112 8 (word sig.dropLast.length) rfl
  go_store user text_ h text run 120 8 c.derCap rfl
  go_store user text_ h text run 104 8 c.der rfl
  go_store user text_ h text run 136 8 32 len
  go_store user text_ h text run 144 8 32 room
  go_store user text_ h text run 128 8 (s.regs 0) rfl
  go_forget h [(48, 1, 0), (56, 8, c.key), (64, 8, word key.length), (72, 8, c.keyCap),
    (80, 8, c.der), (88, 8, word sig.dropLast.length), (96, 8, c.derCap), (104, 8, c.der),
    (112, 8, word sig.dropLast.length), (120, 8, c.derCap), (128, 8, s.regs 0), (136, 8, 32),
    (144, 8, 32), (160, 8, link)]
  go_step text run [vm h, off h]
  exact ⟨by simpa using may 0 (by decide), user.read engine.1, h.below user deep,
    by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The method returns the verdict. -/
theorem leave (h : Kept p H layout sp g depth I start first [(160, 8, link)] cost s.mem)
    (text_ : Linked p I start (here, btcdAMD64BaseSigVerifierVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 269) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 168) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := text_.1
  have text := text_.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 160#64) 8 = link := h.holds (160, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 152 8 (by decide), h.get user 160 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.BaseVerify

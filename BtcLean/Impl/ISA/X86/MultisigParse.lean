import BtcLean.Impl.ISA.MultisigMarks
import BtcLean.Impl.ISA.X86.MultisigHold

/-!
  # The parser calls of btcd's opcodeCheckMultiSig on x86-64

  The walk checks the encoding of a new signature and parses it. Two bytes in
  the record keep the result for the next keys.

  Checked claims:
  * Each straight run of these instructions ends at the stated address with the
    stated registers and memory.
  * After a refused signature the walk is on its way back to its head.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Call Item marked)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g rec : Word}
  {depth off : Nat} {c : Call} {i j cost d ops : Nat} {flags : Script.Flags}
  {start first : Memory} {t : Taken} {key sig : Item} {s : State}
  {kind : BitVec 32} {w : Nat → Word} {l : Segwit.Fields}

/-- The words of the frame during the first pass over a signature. -/
abbrev markWords (c : Call) (t : Taken) (i j : Nat) (key sig : Item) (kind : BitVec 32)
    (rec : Word) : Segwit.Fields := (288, 8, rec) :: holdWords c t i j key sig kind

/-- The Script flags never set the bit of STRICTENC. -/
theorem flagWord_strict (flags : Script.Flags) : (Spend.flagWord flags).getLsbD 11 = false := by
  cases flags
  decide +revert +kernel

/-- The walk loads its counters and goes back to its head. -/
theorem reload (h : Kept p H layout sp g depth I start first (passWords c t i j) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + word off) sp g s) (place : off ∈ [2815, 2967, 3549]) :
    CheckedArrives p s fun u => (Runs (here + 2217) sp g u ∧
      Counters c t i (c.keys.length - j) u.regs ∧ u.regs 7 = word j) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · go_step text 2217 run [known% h 184 8 (word j), known% h 216 8 (word (c.keys.length - j)),
      known% h 112 8 (word c.sigs.length), known% h 280 8 t.sigs,
      known% h 168 8 (word c.keys.length), known% h 320 8 t.keys, known% h 128 8 (word i),
      known% h 208 8 (word (c.sigs.length - i))]
    exact ⟨h.get user 184 8 (by decide), h.get user 216 8 (by decide), h.get user 112 8 (by decide),
      h.get user 280 8 (by decide), h.get user 168 8 (by decide), h.get user 320 8 (by decide),
      h.get user 128 8 (by decide), h.get user 208 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      rfl⟩

/-- The walk asks for the encoding of a new signature. -/
theorem askEncoding (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2469) sp g s) (r2 : s.regs 2 = rec)
    (r9 : s.regs 9 = word (sig.bytes.length - 1)) (r6 : s.regs 6 = word sig.cap)
    (flagsAt : ∀ m, Kept p H layout sp g depth I start first
      (markWords c t i j key sig kind rec ++ buffers w) cost m →
        UserSpan p.readable c.vm 4 ∧ readLE m c.vm 4 = Spend.flagWord flags) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        (markWords c t i j key sig kind rec ++ buffers w) cost m ∧
      Enters btcdAMD64CheckSignatureEncodingBase (here + 2758) sp g m u ∧ u.regs 0 = c.vm ∧
      u.regs 3 = sig.ptr ∧ u.regs 1 = word (sig.bytes.length - 1) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r2]
  go_put user code h text 288 8 rec rfl
  have f := flagsAt _ h
  go_step text run [known% h 632 8 c.vm, f.2]
  refine ⟨h.get user 632 8 (by decide), f.1, ?_⟩
  rw [Spend.flagWord_loaded, flagWord_strict, ite_eq_left (by decide)]
  go_step text run []
  go_put user code h text 272 8 0 rfl
  go_step text run [known% h 68 4 (kind.zeroExtend 64)]
  refine ⟨h.get user 68 4 (by decide), ?_⟩
  go_step text run [known% h 312 8 sig.ptr, r9, r6]
  go_forget h (markWords c t i j key sig kind rec ++ buffers w)
  exact ⟨h.get user 312 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The opcode returns the error of an encoding check. -/
theorem refuse (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (592, 8, c.back) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (canonical : c.back.toNat < 2 ^ 47) (run : Runs (here + word off) sp g s)
    (place : off ∈ [2758, 2925, 3540]) (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => (Runs c.back (sp + word 600) g u ∧ u.regs 0 ≠ 0) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have held : readLE s.mem (sp + 592#64) 8 = c.back := h.holds _ mem
  refine from_pc run.pc ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run []
    rw [held]
    exact ⟨h.get user 584 8 (by decide), h.get user 592 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, bad⟩

/-- The encoding is good, so the walk parses the signature. -/
theorem askSignature (h : Kept p H layout sp g depth I start first
      (markWords c t i j key sig kind rec ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2758) sp g s) (good : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64ECDSASignatureParsesBase (here + 2796) sp g s.mem u ∧
      u.regs 0 = sig.ptr ∧ u.regs 3 = word (sig.bytes.length - 1) ∧ u.regs 1 = word sig.cap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 312 8 sig.ptr, known% h 136 8 (word (sig.bytes.length - 1)),
    known% h 160 8 (word sig.cap)]
  exact ⟨h.get user 312 8 (by decide), h.get user 136 8 (by decide), h.get user 160 8 (by decide),
    h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The walk notes the result of the parser in the record. -/
theorem Paused.markSig {ok : Bool} (h : Paused p H I sp depth c start first d ops cost
      (markWords c t i j key sig kind rec) s.mem)
    (b : Block p H I sp c.vm depth rec 32 s.mem) (place : Placed H sp first rec 32)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 2796) sp c.thread s)
    (bit : (s.regs 0).truncate 8 = (if ok then 1 else 0 : BitVec 8)) :
    CheckedArrives p s fun u => (Runs (if ok then here + 2893 else here + 2815) sp c.thread u ∧
        (ok = true → u.regs 10 = key.ptr)) ∧
      Paused p H I sp depth c start first d ops cost (markWords c t i j key sig kind rec) u.mem ∧
      GoSpent H sp [(rec, 32)] 0 s.mem u.mem ∧ u.mem = marked s.mem rec (s.regs 0) := by
  have ex := code.1
  have k := h.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have above : Above (markWords c t i j key sig kind rec) := of_decide_eq_true rfl
  refine from_pc run.pc ?_
  go_step text run [known% k 288 8 rec]
  refine ⟨k.get user 288 8 (by decide), ?_⟩
  refine h.store user code b place above 24 1 rfl (by decide) fun m1 eq1 h e1 text => ?_
  go_step text run []
  refine h.store user code (b.spent e1) place above 25 1 rfl (by decide)
    fun m2 eq2 h e2 text => ?_
  have k := h.stage.kept
  have both := e1.trans e2
  have eq : m2 = marked s.mem rec (s.regs 0) := by
    rw [eq2, eq1]
    rfl
  cases ok
  · go_step text 2815 run [bit]
    rw [ite_eq_right (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      nofun⟩, h, both, eq⟩
  go_step text run [bit]
  rw [ite_eq_left (by decide)]
  go_step text 2893 run [known% k 328 8 key.ptr]
  exact ⟨k.get user 328 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, fun _ => rfl⟩, h, both, eq⟩

end BtcLean.Impl.ISA.X86.Multisig

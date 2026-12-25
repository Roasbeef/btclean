import BtcLean.Impl.ISA.X86.FrameMove
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.TaprootBuild

/-!
  # The result area of the tapscript verifier constructor on x86-64

  newBaseTapscriptSigVerifier returns a record of 288 bytes in the frame of its
  caller. The compiler clears this area at the entry and again before each
  return with a loop of four rounds. Each loop has its own registers.

  Checked claims:
  * Each loop ends after four rounds and changes only the result area.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of newBaseTapscriptSigVerifier. -/
abbrev maker : Word := btcdAMD64NewBaseTapscriptSigVerifierBase

/-- The code of the constructor. -/
abbrev makerText : Word × Array (BitVec 8) := (maker, btcdAMD64NewBaseTapscriptSigVerifier)

/-- The parts of the stack that the constructor may change. -/
def makerArea : List (Nat × Nat) := [(0, 152), (152, 344)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm x y : Word}
  {depth cost off n : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The state of the constructor with one control state. -/
abbrev InMaker := ReadyIn 496 makerArea

/-- One round of a loop. The register `d` holds the address, and `c` counts. -/
def ClearRound (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (loop done : Word) (d c off n : Nat)
    (s : State) (t : State) : Prop :=
  InMaker p H sp g depth I start first (Runs (if n = 1 then done else loop) sp g) l cost t ∧
    t.regs d = sp + word (off + 64) ∧ t.regs c = word (n - 1) ∧
    ∀ k ∈ [0, 1, 3, 6, 7, 8, 9], k ≠ d → k ≠ c → t.regs k = s.regs k

/-- The addresses and counts of the four rounds. -/
abbrev Turn (off n : Nat) : Prop := (off, n) ∈ [(152, 4), (216, 3), (280, 2), (344, 1)]

/-- One vector store of a round clears 16 bytes at offset `o` of the frame. -/
macro "clear_step " user:ident seat:ident text:ident code:ident at_:ident o:num : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, $at_:ident]
     refine putWordsAt $user $seat $code $o (by simp only [word]; try bv_decide)
       (by simp only [word]; try bv_decide) (of_decide_eq_true rfl) (by decide)
       fun _ $seat $text => ?_
     have $seat := ($seat).forget fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))

/-- One round of a loop clears 64 bytes, moves the address and counts down. -/
local macro "clear_round " user:ident h:ident code:ident at_:ident count:ident a:num b:num c:num
    d:num : tactic =>
  `(tactic|
    (have run := ($h).run
     refine from_pc run.pc ?_
     have text := ($code).now ($h).locals.frame
     have ex := ($code).1
     have seat := ($h).locals
     dsimp only at text ex
     clear_step $user seat text $code $at_ $a
     clear_step $user seat text $code $at_ $b
     clear_step $user seat text $code $at_ $c
     clear_step $user seat text $code $at_ $d
     x86_block text
     simp only [$at_:ident, $count:ident]
     refine ⟨by dsimp only; decide, _, .refl,
       ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
       by simp [X86.put, word, BitVec.add_assoc], by simp [X86.put, word], fun k _ ne ne' => by
         simp [X86.put, ne, ne']⟩))

/-- The words that survive the first loop. -/
abbrev early (link x y : Word) : Fields := [(464, 8, y), (440, 8, x), (144, 8, link)]

/-- One round of the first loop. -/
theorem clearEntry (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 56) sp g) (early link x y) cost s)
    (turn : Turn off n) (at_ : s.regs 2 = sp + word off) (count : s.regs 12 = word n) :
    CheckedArrives p s (ClearRound p H sp g depth I start first (early link x y) cost (maker + 56)
      (maker + 84) 2 12 off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round user h code at_ count 152 168 184 200
  · clear_round user h code at_ count 216 232 248 264
  · clear_round user h code at_ count 280 296 312 328
  clear_round user h code at_ count 344 360 376 392

/-- One round of the loop before the return with an error. -/
theorem clearError (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 265) sp g) [(144, 8, link)] cost s)
    (turn : Turn off n) (at_ : s.regs 2 = sp + word off) (count : s.regs 6 = word n) :
    CheckedArrives p s (ClearRound p H sp g depth I start first [(144, 8, link)] cost (maker + 265)
      (maker + 292) 2 6 off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round user h code at_ count 152 168 184 200
  · clear_round user h code at_ count 216 232 248 264
  · clear_round user h code at_ count 280 296 312 328
  clear_round user h code at_ count 344 360 376 392

/-- The words that survive the loop before the copy of the record. -/
abbrev late (link vm : Word) : Fields := [(488, 8, vm), (144, 8, link)]

/-- One round of the loop before the copy of the record. -/
theorem clearRecord (user : Canonical p) (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (Runs (maker + 329) sp g) (late link vm) cost s)
    (turn : Turn off n) (at_ : s.regs 1 = sp + word off) (count : s.regs 2 = word n) :
    CheckedArrives p s (ClearRound p H sp g depth I start first (late link vm) cost (maker + 329)
      (maker + 356) 1 2 off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round user h code at_ count 152 168 184 200
  · clear_round user h code at_ count 216 232 248 264
  · clear_round user h code at_ count 280 296 312 328
  clear_round user h code at_ count 344 360 376 392

/-- A loop of this form ends after four rounds. -/
theorem rounds {loop done : Word} {d c : Nat}
    (step : ∀ t off n, Turn off n →
      InMaker p H sp g depth I start first (Runs loop sp g) l cost t → t.regs d = sp + word off →
      t.regs c = word n →
      CheckedArrives p t (ClearRound p H sp g depth I start first l cost loop done d c off n t))
    (h : InMaker p H sp g depth I start first (Runs loop sp g) l cost s)
    (at_ : s.regs d = sp + word 152) (count : s.regs c = word 4) :
    Served p lib (fun t => InMaker p H sp g depth I start first (Runs done sp g) l cost t ∧
      t.regs d = sp + word 408 ∧
      ∀ k ∈ [0, 1, 3, 6, 7, 8, 9], k ≠ d → k ≠ c → t.regs k = s.regs k) s := by
  refine .block (step s 152 4 (by decide) h at_ count) fun t1 ⟨h1, a1, c1, k1⟩ => ?_
  refine .block (step t1 216 3 (by decide) h1 a1 c1) fun t2 ⟨h2, a2, c2, k2⟩ => ?_
  refine .block (step t2 280 2 (by decide) h2 a2 c2) fun t3 ⟨h3, a3, c3, k3⟩ => ?_
  refine .block (step t3 344 1 (by decide) h3 a3 c3) fun t4 ⟨h4, a4, _, k4⟩ => .done ⟨h4, a4, ?_⟩
  intro k mem ne ne'
  exact (k4 k mem ne ne').trans ((k3 k mem ne ne').trans
    ((k2 k mem ne ne').trans (k1 k mem ne ne')))

end BtcLean.Impl.ISA.X86.Taproot

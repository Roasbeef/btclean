import BtcLean.Impl.ISA.RV64.WitnessAcceptCode
import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # verifyWitnessProgram for a Taproot output without a witness on RV64

  btcd returns an error before it makes the Taproot data.

  Checked claims:
  * `VacantAsked.runs`: every run returns an error and changes only the argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f vm prog link wit : Word}
  {G : Ground} {lib : Library} {d room : Nat}

/-- With active Taproot rules a program of version one with 32 bytes needs a witness. -/
theorem vacant (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog 32 1) (none : r 12 = 0)
    (mark : readLE m (vm + 82) 1 = 0) (flags : readLE m vm 4 &&& 65536 ≠ 0) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 1126 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have hop : CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 1022 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧
        t.regs 5 = word 32 ∧ t.regs 6 = prog ∧ t.regs 12 = 0 ∧ t.mem = m := by
    numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 52 20
    simp only [self, first, long]
    refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by simpa using there)]
    rv_block mapped
    simp only [self, version]
    refine ⟨slot _ (by decide) (by decide), ?_⟩
    rw [ite_eq_left (by decide)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl, none, rfl⟩
  refine hop.next ?_
  rintro ⟨_, r, m1⟩ ⟨pc, sp, g, self1, five, six, none1, mem⟩
  dsimp only at pc sp g self1 five six none1 mem
  subst pc m1
  rw [← sp, ← g]
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1022 48
  rw [six, ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [self1, version]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [five, ite_eq_right (by decide)]
  rv_block mapped
  simp only [self1, mark]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [self1]
  refine ⟨slot_first 4 read lined (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [beq_iff_eq]
    exact flags)]
  rv_block mapped
  rw [none1, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- The error for a missing witness. -/
theorem error_vacant (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify [1162] 360 ⟨verify + word 1126, r, m⟩ := by
  refine ⟨60, ?_, 42, 1162, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1126 36

/-- The way out at the offset 1162. -/
theorem back_vacant (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 1162, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1162 18
  time_return

/-- The premises of a call for a Taproot output without a witness. The frame of the function
is at `f`, with `d` bytes of stack below it. -/
structure VacantAsked (G : Ground) (lib : Library) (f : Word) (d : Nat) (link prog : Word) :
    Prop where
  /-- The code, in a later memory. -/
  code : ∀ m, (∀ x, G.I x → m x = G.start x) →
    Linked G.p (fun x => G.I x ∨ False) m (verify, btcdRV64VerifyWitnessProgram)
  /-- The conversion of an error, in a later memory. -/
  box : ∀ m, (∀ x, G.I x → m x = G.start x) → BoxCode (G.later (fun _ => False) m) lib
  /-- The stack, the goroutine and the main stack. -/
  stage : Stage G ⟨f + word 384, 384 + d, 48⟩ G.start
  /-- The stack covers all callees. -/
  deep : 40 ≤ d
  /-- The return address is even. -/
  even : link &&& ~~~1 = link
  /-- The engine holds the program. -/
  stored : Stored G.p G.start G.vm prog 32 1
  /-- The words of the program are in use, outside of the stack area. -/
  fields : GoOwned G.p G.H ⟨f + word 384, 384 + d, 48⟩ G.I (G.vm + 384) 32 G.start
  /-- The flags of the engine and the mark for P2SH are inputs. -/
  flags : Span G.I G.vm 128
  /-- The Taproot rules are active, and the input is not marked as P2SH. -/
  active : readLE G.start G.vm 4 &&& 65536 ≠ 0 ∧ readLE G.start (G.vm + 82) 1 = 0
  /-- There is enough heap. -/
  rich : G.H.charge 24 ≤ G.H.room G.start

/-- The function returns an error. -/
theorem VacantAsked.runs (H : VacantAsked G lib f d link prog)
    (ret : r 1 = link) (stack : r 2 = f + word 384) (thread : r 27 = G.g)
    (args : r 10 = G.vm ∧ r 11 = wit ∧ r 12 = word 0 ∧ r 13 = word room) :
    Served G.p lib (fun u => Leaving G f [] (G.H.charge 24) link u ∧ u.regs 10 ≠ 0)
      ⟨verify, r, G.start⟩ := by
  have code0 := H.code G.start fun _ _ => rfl
  have code : Linked G.p G.I G.start (verify, btcdRV64VerifyWitnessProgram) :=
    ⟨code0.1, code0.2.1.mono fun _ s => s.resolve_right id, code0.2.2⟩
  refine .block (enters (own := []) (rs := []) H.stage le_rfl code ret stack thread args
    nofun ⟨.nil, nofun⟩) fun t ⟨S, a10, _, a12⟩ => ?_
  obtain ⟨_, r1, m⟩ := t
  obtain ⟨pc, sp, g, P⟩ := S
  dsimp only at pc sp g P a10 a12
  subst pc
  have self := H.code _ P.same
  have stored : Stored G.p m G.vm prog 32 1 := by
    obtain ⟨read, lined, one, there, two, three⟩ := H.stored
    have clear : ∀ y, Hits (G.vm + 384, 32) y → m y = G.start y := fun y hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      refine P.spent.kept _ (H.fields.safe.2 i lt) fun r mem => ?_
      obtain rfl := List.mem_singleton.mp mem
      have := H.stage.frame.held.off_high (off := 8) (n := 32) (H.fields.off.2 i lt)
        (by dsimp only; decide)
      rwa [show f + word 384 + word 8 = f + word 392 from BitVec.add_assoc _ _ _] at this
    have at_ (o : Nat) (fits : o + 8 ≤ 32) :
        readLE m (G.vm + (384 + word o)) 8 = readLE G.start (G.vm + (384 + word o)) 8 := by
      rw [← BitVec.add_assoc]
      exact Loop.read_part clear H.fields.read.1 fits
    exact ⟨read, lined, (at_ 8 (by decide)).trans one, there, (at_ 16 (by decide)).trans two,
      (at_ 0 (by decide)).trans three⟩
  have first {o n : Nat} (fits : o + n ≤ 128) :
      readLE m (G.vm + word o) n = readLE G.start (G.vm + word o) n :=
    Taproot.read_kept P.same (H.flags.field o n fits)
  have zero := first (o := 0) (n := 4) (by decide)
  rw [show G.vm + word 0 = G.vm from BitVec.add_zero _] at zero
  refine .block (vacant self.1 self.2.2 a10 stored a12 ((first (o := 82) (n := 1) (by decide)).trans
    H.active.2) (by rw [zero]; exact H.active.1)) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, sp2, g2, mem⟩
  dsimp only at pc sp2 g2 mem
  subst pc m2
  have b := P.body (qs := []) nofun
  refine Body.refuse (G := G.later (fun _ => False) m) b (base := verify) (off := 360)
    (exits := [1162]) (link := link) (H.box _ P.same) (sp2.trans sp) (g2.trans g)
    (error_vacant self.1 self.2.2 (sp2.trans sp) b.low.2.1 b.low.2.2) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by simp [kept]) ?_
    (fun e mem q heap sp g c => ?_) fun u pc sp g c bad => .done ⟨⟨pc, sp, g, ?_⟩, bad⟩
  · rw [Nat.zero_add]
    exact P.room (by rw [Nat.zero_add]; exact H.rich)
  · obtain rfl := List.mem_singleton.mp mem
    refine back_vacant self.1 (c.stage.frame.mapped self.2.1 self.2.2) sp ?_ H.even c.low.1
      c.low.2.2
    have := c.words (0, link) (.head _)
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  · refine (P.spent.trans (c.spent.wider (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _) le_rfl)).weaken (Nat.le_of_eq ?_)
    rw [Nat.zero_add, Nat.zero_add]
    rfl

end BtcLean.Impl.ISA.RV64.WitnessStart

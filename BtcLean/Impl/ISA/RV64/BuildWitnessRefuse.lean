import BtcLean.Impl.ISA.FinalTokenLength
import BtcLean.Impl.ISA.RV64.BuildWitnessNativeReturn
import BtcLean.Impl.ISA.RV64.BuildWitnessNestedPush
import BtcLean.Impl.ISA.RV64.BuildWitnessRefusal

/-!
  # btcd's buildWitnessProgram refuses a spend on RV64

  Checked claims:
  * For a native witness program, the function returns ErrWitnessMalleated if the input
    script is not empty.
  * For a P2SH input without a witness program, it returns ErrWitnessUnexpected if there is
    a witness.
  * For a P2SH input whose redeem script is a witness program, it returns
    ErrWitnessMalleatedP2SH if the input script is not the direct push of the redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.FinalToken (last)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp len old g data cap : Word}
  {live R : Word → Prop} {bytes sig program : List UInt8} {ver : Nat} {present : Bool} {s : State}
  {respond : State → Option State}

/-- After a positive test of the output script, an input script that is not empty leads to
the first error. -/
theorem branchNative
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (yes : r 10 = 1) (given : readLE m (sp + 112) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64BuildWitnessProgramBase + Refusal.malleated.start ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr given)]
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- If the push of the redeem script has another length than the input script, then this
leads to the third error. -/
theorem branchLength
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (nil : r 13 = 0) (size : readLE m (sp + 112) 8 = len) (differ : r 11 ≠ len) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 298, r, m⟩ (fun t =>
      t.pc = btcdRV64BuildWitnessProgramBase + Refusal.wrapped.start ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, size]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fun eq => differ (Eq.symm eq))]
  iterate 2 rv_block mapped
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- For a native witness program with an input script, `buildWitnessProgram` returns
ErrWitnessMalleated. -/
theorem refuses_native (env : Setup p live old m) (parser : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data cap bytes) (image : Image p live m old)
    (free : StackClear live old) (kept : Preserved live old 296 m s.mem)
    (entry : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (thread : s.regs 27 = g) (even : s.regs 1 &&& ~~~1 = s.regs 1) (given : s.regs 12 ≠ 0)
    (ptr : s.regs 14 = data) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = if present then 1 else 0)
    (found : Script.witnessProgram? bytes = some (ver, program))
    (runtime : Runtime p respond (protect live old) s) :
    ∃ t, ViaRefusal .malleated p respond old s t ∧
      Returns p t (Refused .malleated live old (frame old) 153 s) := by
  obtain ⟨_, rs, out⟩ := s
  dsimp only at entry stack thread even given ptr len witness kept
  subst entry
  obtain ⟨read, write, aligned, guard, space, -, readable, apart, contents⟩ :=
    testResources env parser ctx free kept stack thread
  have now := image.after kept
  have safe := separate (free _ _ now.build.2.2.1 now.build.2.2.2)
  have gap := separate (free _ _ now.test.2.2.1 now.test.2.2.2)
  obtain ⟨⟨_, args, heap⟩, first, ⟨dest, link, top, tg, addr, length, _, saved⟩, size, -⟩ :=
    callTestSlots present now.build.1 now.build.2.1 safe write aligned
      (stack.trans (caller old).symm) guard space witness
  dsimp only at dest link top tg addr length saved size
  subst dest
  obtain ⟨_, ⟨_, regs, mem⟩, body, _, step, back, rsp, tls, yes, same⟩ :=
    Program.isProgram (saved.1.mapped gap now.test.1) now.test.2.1
      (gap.storeField 8 8 (by decide))
      (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) top
      (by rw [link]; decide +kernel) (addr.trans ptr) (length.trans len) readable
      (apart.storeField 8 8 (by decide))
      (fun i hi => (saved.1.byte apart hi).trans (contents i hi)) found
  dsimp only at back rsp tls yes same
  rw [link] at back
  subst back same
  have held := saved.afterTest data
  obtain ⟨u, path, at_, top', tg', same⟩ :=
    branchNative (held.1.mapped safe now.build.1) now.build.2.1 read aligned rsp yes
      (by simp (disch := decide) only [DisjointRead.read_field, size]; exact given)
  refine finishes at_ top' (tg'.trans (tls.trans tg)) (first.trans ((body.tail step).trans path))
    env now runtime read write aligned even ?_ ?_ ?_
    (fun _ _ alive gap => separate (free _ _ alive gap))
    fun _ _ gap => gap
  · rw [same]; exact held.2.1
  · rw [same]; simpa only [caller] using held.2.2.1
  · rw [same]; exact of_framed held.1

/-- The frame of the function is in its stack area. -/
theorem lowest_frame {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 505 a n) :
    DisjointRead sp 153 a n := by
  have := gap.storeField 352 153 (by decide)
  rwa [show lowest sp + BitVec.ofNat 64 352 = sp from (lowest_at sp).1] at this

/-- For a P2SH input with a witness, `buildWitnessProgram` returns ErrWitnessUnexpected if
the last push of the input script is no witness program. -/
theorem refuses_unexpected (env : Setup p live old m) (image : Image p live s.mem old)
    (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = 1) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (last sig).data = none)
    (access : RedeemAccess p s.mem (frame old) (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest (frame old)) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead (frame old) 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec)
    (free : ∀ a j, Span live a j → DisjointRead old 296 a j →
      DisjointRead (lowest (frame old)) 505 a j)
    (runtime : Runtime p respond (protect live old) s) :
    ∃ t, ViaRefusal .unexpected p respond old s t ∧
      Returns p t (Refused .unexpected live old (lowest (frame old)) 505 s) := by
  obtain ⟨u, heap, run, opening, outer, at_, ⟨top, thread⟩, framed, kept⟩ :=
    misses pc (stack.trans (caller old).symm) size len (by rw [witness]; rfl) bound hash pushes
      absent ⟨⟨image.build.1, image.build.2.1⟩, image.test.1, image.test.2.1⟩ access marker safe
      marked script outside contents
  rw [witness] at at_
  refine finishes at_ top thread run env image runtime (RedeemAccess.own access.read)
    (RedeemAccess.own access.write) (lined access.aligned) even kept.1 ?_
    ((of_framed opening).trans (of_framed (low_framed framed))) free fun _ _ => lowest_frame
  have far : DisjointRead (lowest (frame old) + 0#64) 416 (lowest (frame old) + 440) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, show lowest (frame old) + 440 = frame old + 88 by
    conv_rhs => rw [← (lowest_at (frame old)).1]
    rw [BitVec.add_assoc]; rfl] at far
  have := (framed _ _ far).trans outer
  rwa [caller] at this

/-- For a P2SH input whose redeem script is a witness program, `buildWitnessProgram` returns
ErrWitnessMalleatedP2SH if the input script is not the direct push of the redeem script. -/
theorem refuses_wrapped (env : Setup p live old m) (image : Image p live s.mem old)
    (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = s.regs 17 &&& 1) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (found : Script.witnessProgram? (last sig).data = some (ver, program))
    (wrong : sig ≠ UInt8.ofNat (last sig).data.length :: (last sig).data)
    (access : RedeemAccess p s.mem (frame old) (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (nested : NestedCode p R (frame old) s.mem) (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest (frame old)) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead (frame old) 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec)
    (given : Span R (s.regs 11) sig.length) (more : ∀ x, live x → R x)
    (free : ∀ a j, Span live a j → DisjointRead old 296 a j →
      DisjointRead (lowest (frame old)) 505 a j)
    (runtime : ∀ k, k + (last sig).data.length ≤ sig.length →
      (last sig).data = (sig.drop k).take (last sig).data.length →
      CanonicalPush.Runtime p (helperLive R (frame old)) respond (pushFrame (frame old))
        (s.regs 27) (s.regs 11 + word k) (last sig).data.length s ∧
      ∀ u, CanonicalPush.Via p respond (pushFrame (frame old)) (s.regs 27) (s.regs 11 + word k)
        (last sig).data.length s u → Runtime p respond (protect live old) u) :
    ∃ u t k, k + (last sig).data.length ≤ sig.length ∧
      CanonicalPush.Via p respond (pushFrame (frame old)) (s.regs 27) (s.regs 11 + word k)
        (last sig).data.length s u ∧
      ViaRefusal .wrapped p respond old u t ∧
      Returns p t (Refused .wrapped live old (lowest (frame old)) 505 s) := by
  have few := Program.size found
  have some' : sig ≠ [] := by
    rintro rfl
    simp [last, Script.Token.readAll] at few
  obtain ⟨u, k, c, ⟨inside, place⟩, -, via, pc', top, thread, count, nil, -, -, same, link, kept,
      -⟩ :=
    pushes_nested pc (stack.trans (caller old).symm) size len witness bound hash pushes some' rfl
      found ⟨⟨image.build.1, image.build.2.1⟩, image.test.1, image.test.2.1⟩ access nested marker
      safe marked script outside contents given fun k inside place => (runtime k inside place).1
  have framed : Preserved live (lowest (frame old)) 505 s.mem u.mem := fun a n alive gap =>
    same a n (alive.mono more) gap
  have short := access.short
  obtain ⟨_, regs, heap⟩ := u
  dsimp only at pc' top thread count nil same link kept framed
  subst pc'
  have build := framed.mapped image.build.2.2.1
    (free _ _ image.build.2.2.1 image.build.2.2.2) image.build.1
  obtain ⟨v, path, at_, top', tg, eq⟩ :=
    branchLength build image.build.2.1 (RedeemAccess.own access.read) (lined access.aligned) top nil
      kept.2.2.2.1 (by
        rw [count]
        intro eq
        have := congrArg BitVec.toNat eq
        rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        exact wrong (FinalToken.last_push pushes (by rintro nil; simp [nil] at few) this.symm))
  obtain ⟨t, tail, done⟩ := finishes at_ top' (tg.trans thread) path env image
    ((runtime k inside place).2 _ via) (RedeemAccess.own access.read)
    (RedeemAccess.own access.write) (lined access.aligned) even (by rw [eq]; exact kept.1)
    (by rw [eq]; rwa [caller] at link) (by rwa [eq]) free fun _ _ => lowest_frame
  exact ⟨_, t, k, inside, via, tail, done⟩

end BtcLean.Impl.ISA.RV64.BuildWitness

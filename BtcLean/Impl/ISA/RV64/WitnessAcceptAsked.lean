import BtcLean.Impl.ISA.RV64.WitnessAcceptTake
import BtcLean.Impl.ISA.RV64.WitnessAcceptTools
import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # The premises of verifyWitnessProgram for a later version on RV64

  Checked claims:
  * `LaterAsked.now`: while the function runs, the engine keeps the program and the item on
    the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Stacked)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The premises of a call for a program of the version `n`, which starts no script. The
frame of the function is at `f`, with `d` bytes of stack below it. The item `x` is the only
one on the main stack. -/
structure LaterAsked (G : Ground) (lib : Library) (f : Word) (d : Nat) (link prog : Word)
    (program : List UInt8) (n : Nat) (x : Item) : Prop where
  /-- The code and the library, in a later memory. -/
  code : ∀ m, (∀ x, G.I x → m x = G.start x) → AcceptCode (G.later (fun _ => False) m) lib
  /-- The stack, the goroutine and the main stack. -/
  stage : Stage G ⟨f + word 384, 384 + d, 48⟩ G.start
  /-- The stack covers all callees. -/
  deep : 40 ≤ d
  /-- The return address is even. -/
  even : link &&& ~~~1 = link
  /-- The engine holds the program. -/
  stored : Stored G.p G.start G.vm prog program.length n
  /-- The words of the program are in use, outside of the stack area. -/
  fields : GoOwned G.p G.H ⟨f + word 384, 384 + d, 48⟩ G.I (G.vm + 384) 32 G.start
  /-- The version is not zero. The program has a Go length. -/
  small : (n ≠ 0 ∧ n < 2 ^ 63) ∧ program.length < 2 ^ 63
  /-- The flags of the engine and the mark for P2SH are inputs. No flag forbids unknown
  programs. -/
  flags : Span G.I G.vm 128 ∧ readLE G.start G.vm 4 &&& 8192 = 0
  /-- This is not a Taproot spend. -/
  quiet : n = 1 → program.length = 32 → readLE G.start (G.vm + 82) 1 = 0 →
    readLE G.start G.vm 4 &&& 65536 = 0
  /-- The program can be read. -/
  program : Span G.p.readable prog program.length
  /-- The main stack. -/
  stack : Stacked G.p G.I G.start (G.vm + 296) G.main G.rows [x]
  /-- Its item is one byte, neither zero nor the negative zero. -/
  item : ∃ b, x.bytes = [b] ∧ b ≠ 0 ∧ b ≠ 0x80
  /-- There is enough heap. -/
  rich : G.H.charge 24 ≤ G.H.room G.start

variable {G : Ground} {lib : Library} {f link prog wit : Word} {d n cost room k : Nat}
  {program : List UInt8} {x : Item} {m : Memory} {l : List (Nat × Word)}

/-- The state of the engine in a later memory. -/
theorem LaterAsked.now (H : LaterAsked G lib f d link prog program n x)
    (P : Phase G (fun _ => False) f d 384 32 [] [] G.start cost l m) :
    Stored G.p m G.vm prog program.length n ∧ Single G.p m G.vm G.main x.ptr ∧
      readLE m G.vm 4 = readLE G.start G.vm 4 ∧
      readLE m (G.vm + 82) 1 = readLE G.start (G.vm + 82) 1 ∧
      Stacked G.p G.I m (G.vm + 296) G.main G.rows [x] := by
  have spent := P.spent
  rw [show f + word (384 + 8) = f + word 384 + word 8 by
    rw [BitVec.add_assoc]; rfl] at spent
  have st : Stacked G.p G.I m (G.vm + 296) G.main G.rows [x] :=
    H.stage.same H.stack spent (by dsimp only; decide)
  have frame := P.stage.frame
  have S := P.stage
  have clear : ∀ y, Hits (G.vm + 384, 32) y → m y = G.start y := fun y hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine spent.kept _ (H.fields.safe.2 i lt) fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact H.stage.frame.held.off_high (off := 8) (n := 32) (H.fields.off.2 i lt)
      (by dsimp only; decide)
  have at_ (o : Nat) (fits : o + 8 ≤ 32) :
      readLE m (G.vm + (384 + word o)) 8 = readLE G.start (G.vm + (384 + word o)) 8 := by
    rw [← BitVec.add_assoc]
    exact Loop.read_part clear H.fields.read.1 fits
  obtain ⟨read, lined, one, there, two, three⟩ := H.stored
  have first {o n : Nat} (fits : o + n ≤ 128) :
      readLE m (G.vm + word o) n = readLE G.start (G.vm + word o) n :=
    Taproot.read_kept P.same (H.flags.1.field o n fits)
  have zero := first (o := 0) (n := 4) (by decide)
  rw [show G.vm + word 0 = G.vm from BitVec.add_zero _] at zero
  obtain ⟨b, bytes, some_, positive⟩ := H.item
  have row := st.2.2.1.1
  have at0 : StackPush.slot G.main ([] : List Item).length = G.main := by
    simp [StackPush.slot, word]
  rw [at0] at row
  have item := st.2.2.2 x (.head _)
  have byte : readLE m x.ptr 1 = b.toBitVec.zeroExtend 64 := by
    have := item.2.1 0 (by simp [bytes])
    rw [show x.ptr + word 0 = x.ptr from BitVec.add_zero _] at this
    rw [readByte, this]
    simp [bytes]
  refine ⟨⟨read, lined, (at_ 8 (by decide)).trans one, there, (at_ 16 (by decide)).trans two,
    (at_ 0 (by decide)).trans three⟩, ?_, zero, first (o := 82) (n := 1) (by decide), st⟩
  have even : (G.vm + 296).toNat % 8 = 0 := by
    have := S.lined.1
    change G.vm.toNat % 8 = 0 at this
    rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
    omega
  have base := bytes ▸ item.1
  exact {
    read := read
    write := slot_first 8 S.depth.write even (by decide) (by decide)
    lined := lined
    header := ⟨S.header.1, st.1⟩
    row := ⟨SavedStack.front S.rows.read (show 24 ≤ _ by have := S.wide.1; omega), S.lined.2⟩
    item := ⟨by simpa using row.1, by simpa [bytes, word] using row.2.1⟩
    byte := by
      refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · exact (base.mono fun _ s => s.1)
      · rw [byte]
        intro zero
        exact some_ (UInt8.toBitVec_inj.mp (by
          generalize b.toBitVec = v at zero
          change v = 0
          bv_decide))
      · rw [byte]
        intro same
        exact positive (UInt8.toBitVec_inj.mp (by
          generalize b.toBitVec = v at same
          change v = 128
          bv_decide)) }

end BtcLean.Impl.ISA.RV64.WitnessStart

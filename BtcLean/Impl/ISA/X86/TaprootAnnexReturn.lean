import BtcLean.Impl.ISA.X86.ObjectStore
import BtcLean.Impl.ISA.X86.TaprootAnnexed
import BtcLean.Impl.ISA.X86.TaprootChoice

/-!
  # The return of the annex option on x86-64

  The closure stores the slice of the new hash in the options object.

  Checked claims:
  * The other fields of the object keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The fields of the options object that belong to the extension. -/
abbrev spared (m : Memory) (q : Word) : Fields :=
  [(0, 1, readLE m (q + word 0) 1), (32, 8, readLE m (q + word 32) 8),
    (40, 8, readLE m (q + word 40) 8), (48, 8, readLE m (q + word 48) 8),
    (56, 1, readLE m (q + word 56) 1), (60, 4, readLE m (q + word 60) 4)]

variable {p : Permissions} {H : GoHeap} {sp g q link d : Word} {depth cost : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {script : Bool} {l : Fields} {A : StackArea}

/-- The closure stores the slice and returns. -/
theorem annexReturn (user : Canonical p) (h : ReadyIn 112 annexArea p H sp g depth I start start
      (Runs ((annexed script).1 + 116) sp g) l cost s)
    (code : Linked p I start (annexed script)) (linkAt : (88, 8, link) ∈ l) (objAt : (96, 8, q) ∈ l)
    (canonical : link.toNat < 2 ^ 47) (own : GoOwned p H A I q 64 s.mem)
    (apart : DisjointRead q 64 (sp + 88) 8) (quiet : Quiet p I start) (hash : s.regs 0 = d)
    (size : s.regs 3 = 32) (room : s.regs 1 = 32) :
    CheckedArrives p s fun t => Runs link (sp + 96) g t ∧
      Filled q 64 s.mem ((8, 8, d) :: (24, 8, 32) :: (16, 8, 32) :: spared s.mem q) t.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  have stores : Filled q 64 s.mem (spared s.mem q) s.mem := by
    refine ⟨.refl, ?_, ?_⟩ <;> intro f mem <;>
      simp only [spared, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp
  have objCell : readLE s.mem (sp + 96) 8 = q := h.know (96, 8, _) objAt
  have linkCell : readLE s.mem (sp + 88) 8 = link := h.know (88, 8, _) linkAt
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex code ⊢
    x86_block text
    simp only [zeroAdd, run.stack, objCell, size]
    refine ⟨h.get user (by decide), fill (x := 32) user stores own code.2.1 text 16 8
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 stores text => ?_⟩
    x86_block text
    simp only [zeroAdd, room]
    refine fill (x := 32) user stores own code.2.1 text 24 8 (by simp [Avoid]) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m2 stores text => ?_
    have off : readLE m2 btcdAMD64Barrier 4 = 0 :=
      (stores.writes.read (own.spare (quiet.1.mono fun _ h => h.2))).trans
        ((frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
    x86_block text
    first
      | rw [show btcdAMD64KeyPathWithAnnexBase + (129#64 + (7#64 + 8628776)) = btcdAMD64Barrier by
          decide]
      | rw [show btcdAMD64ScriptPathWithAnnexBase + (129#64 + (7#64 + 8627240)) = btcdAMD64Barrier
          by decide]
    refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
    rw [off, ite_eq_left (by decide)]
    x86_block text
    simp only [zeroAdd, hash]
    refine fill (x := d) user stores own code.2.1 text 8 8 (by simp [Avoid]) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_
    have back : readLE m3 (sp + 88) 8 = link := (stores.writes.read (.single apart)).trans linkCell
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 80) (by decide), h.get user (q := 88) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, stores⟩

end BtcLean.Impl.ISA.X86.Taproot

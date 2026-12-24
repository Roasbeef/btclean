import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.TaprootPicks
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.ObjectStore
import BtcLean.Impl.ISA.X86.TaprootChoice
import BtcLean.Impl.ISA.X86.TaprootReady

/-!
  # The script path option of the btcd BIP341 signature hash on x86-64

  verifyTapscript passes a closure that holds the leaf hash and the position of
  the last code separator. The closure stores them with key version zero.

  Checked claims:
  * The closure selects the BIP342 extension and keeps the annex.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth price : Nat} {I : Word → Prop}
  {start : Memory} {c ptr : Word} {ext : ScriptPathExtension}

/-- The closure stores the extension that it holds. -/
theorem version (user : Canonical p) (deep : 8 ≤ depth)
    (code : Linked p I start (btcdAMD64ScriptPathWithVersionBase, btcdAMD64ScriptPathWithVersion))
    (span : Span (fun x => p.readable x ∧ I x) c 40)
    (entry : readLE start c 8 = btcdAMD64ScriptPathWithVersionBase)
    (ptrAt : readLE start (c + 8) 8 = ptr) (size : readLE start (c + 16) 8 = 32)
    (room : 32 ≤ (readLE start (c + 24) 8).toNat)
    (pos : readLE start (c + 32) 4 = ext.codeSeparatorPosition.toBitVec.zeroExtend 64)
    (leaf : Span (fun x => p.readable x ∧ I x) ptr 32)
    (bytes : ShaReply.argument start ptr 32 = ext.tapleafHash.bytes) (key : ext.keyVersion = 0)
    (quiet : Quiet p I start) :
    Choice p lib H depth price I start c fun x => (x.1, some ext) where
  closure := ⟨by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.1,
    by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.2⟩
  canonical := by rw [entry]; decide
  run a first os q ret g x s call s2 s0 le high frame cached chosen live left := by
    rw [entry] at call
    obtain ⟨sp, D, top⟩ := a
    dsimp only at call le high
    have run := call.run
    have small := frame.enter (d := D) (top := 16) le_rfl high
    have base : GoLocals writerAssert p H ⟨sp, D, 16⟩ g I start s.mem [] [] 0 s.mem :=
      ⟨small, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
    have low : GoLocals writerAssert p H ⟨sp - word 16, D - 16, 32⟩ g I start s.mem
      [(0, 16)] [] 0 s.mem := base.deeper (k := 16) (by dsimp only; omega) rfl
    refine .block (from_pc run.pc ?_) fun t ht => .done ht
    have text := code.now frame
    have ex := code.1
    dsimp only at text ex
    have bound := frame.bound
    have guard := frame.guard
    dsimp only at bound
    have less : (sp - 8).toNat = sp.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
    have bp : sp - 8 - 8 = sp - word 16 + word 0 := by simp only [word]; bv_decide
    have linkAt : sp - 8 = sp - word 16 + word 8 := by simp only [word]; bv_decide
    have low : GoLocals writerAssert p H ⟨sp - word 16, D - 16, 32⟩ g I start s.mem
        [(0, 16)] [(8, 8, ret)] 0 s.mem :=
      { low with
        holds := fun f mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact linkAt ▸ call.link
        inside := fun f mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact (by decide : 8 + 8 ≤ 32) }
    x86_block text
    simp only [zeroAdd, run.stack, run.thread]
    rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
    refine ⟨user.read guard.2.1, ?_⟩
    erw [ite_eq_right (Execute.above (by rw [less]; omega))]
    x86_block text
    simp only [run.stack, bp]
    refine put user low code 0 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 saved text => ?_
    x86_block text
    have f16 := field user span 16 8 (by decide)
    have f24 := field user span 24 8 (by decide)
    have f8 := field user span 8 8 (by decide)
    have f32 := field user span 32 4 (by decide)
    have r16 : readLE m1 (c + 16) 8 = 32 := (saved.frame.read f16.2).trans size
    have r24 : readLE m1 (c + 24) 8 = _ := saved.frame.read f24.2
    have r8 : readLE m1 (c + 8) 8 = ptr := (saved.frame.read f8.2).trans ptrAt
    have r32 : readLE m1 (c + 32) 4 = _ := (saved.frame.read f32.2).trans pos
    simp only [zeroAdd, addZero, s2, s0, r16, r24, r8, r32]
    refine ⟨f16.1, f24.1, f8.1, f32.1, ?_⟩
    have done : GoLocals writerAssert p H ⟨sp, D, 16⟩ g I start s.mem [] [] 0 m1 :=
      (saved.forget (List.forall_mem_nil _)).higher (k := 16) (a := ⟨sp, D, 16⟩) (area := [])
        (l := []) small (by dsimp only; omega)
    have own := (chosen.fresh _ chosen.object).1
    have old (off : Nat) (fits : off + 8 ≤ 64) :
        readLE m1 (q + word off) 8 = readLE s.mem (q + word off) 8 :=
      done.effect.read (own.safe.field off 8 fits) (List.forall_mem_nil _)
    have stores : Filled q 64 m1 [(8, 8, readLE s.mem (q + word 8) 8),
        (16, 8, readLE s.mem (q + word 16) 8), (24, 8, readLE s.mem (q + word 24) 8)] m1 := by
      refine ⟨.refl, of_decide_eq_true rfl, fun f mem => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact old 8 (by decide)
      · exact old 16 (by decide)
      exact old 24 (by decide)
    refine fillBase (x := 1) user stores own code.2.1 text 1 (by simp [Avoid]) (by decide)
      (fun m => by simp [readLE, storeLE]) fun m2 stores text => ?_
    x86_block text
    simp only [zeroAdd, s0]
    refine fill (x := 32) user stores own code.2.1 text 40 8 (by simp [Avoid]) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m3 stores text => ?_
    x86_block text
    simp only [zeroAdd, s0]
    refine fill (x := readLE start (c + 24) 8) user stores own code.2.1 text 48 8 (by simp [Avoid])
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 stores text => ?_
    have off : readLE m4 btcdAMD64Barrier 4 = 0 :=
      (stores.writes.read (own.spare (quiet.1.mono fun _ h => h.2))).trans
        ((saved.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
    x86_block text
    rw [show btcdAMD64ScriptPathWithVersionBase + (36#64 + (7#64 + 8627141)) = btcdAMD64Barrier by
      decide, off]
    refine ⟨user.read (quiet.1.mono fun _ h => h.1), ?_⟩
    rw [ite_eq_left (by decide)]
    x86_block text
    simp only [zeroAdd, s0]
    refine fill (x := ptr) user stores own code.2.1 text 32 8 (by simp [Avoid]) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m5 stores text => ?_
    x86_block text
    simp only [zeroAdd, s0]
    refine fill (x := 0) user stores own code.2.1 text 56 1 (by simp [Avoid]) (by decide)
      (fun _ => by simp [readLE, storeLE]) fun m6 stores text => ?_
    x86_block text
    simp only [zeroAdd, s0]
    refine fill (x := ext.codeSeparatorPosition.toBitVec.zeroExtend 64) user stores own code.2.1
      text 60 4 (by simp [Avoid]) (by decide)
      (fun _ => (RV64.slot_four _ _ _).trans (by bv_decide)) fun m7 stores text => ?_
    have clear : Clear [(q, 64)] (sp - 8) 8 := by
      have lower := own.deeper (k := 16) frame (by dsimp only; omega)
      have gap := (lower.frame (off := 8) (l := 8) (frame.deeper (k := 16) (by dsimp only; omega)
        rfl) (by change 8 + 8 ≤ 16 + top; omega)).flip
      rw [show (StackArea.deeper ⟨sp, D, top⟩ 16).sp + word 8 = sp - 8 from linkAt.symm] at gap
      exact .single gap
    have back : readLE m7 (sp - 8) 8 = ret := by
      refine (stores.writes.read clear).trans ?_
      have known := saved.holds (8, 8, ret) (.tail _ (.head _))
      rwa [show sp - word 16 + word 8 = sp - 8 from linkAt.symm] at known
    x86_block text
    rw [show sp - word 16 + 8 = sp - 8 from linkAt.symm, back]
    have wide {rs : List (Word × Nat)} {cost : Nat} {m heap : Memory}
        (e : GoEffect p writerAssert H sp rs cost m heap)
        (sub : ∀ r ∈ rs, r ∈ touched ⟨sp, D, top⟩ q 0) :
        GoEffect p writerAssert H sp (touched ⟨sp, D, top⟩ q 0) cost m heap :=
      e.mono fun r mem => ⟨r, sub r mem, .refl r⟩
    have e1 := wide done.effect (List.forall_mem_nil _)
    have e2 : GoEffect p writerAssert H sp (touched ⟨sp, D, top⟩ q 0) 0 m1 m7 :=
      (own.after done.effect.grown).own (.head _) stores.writes
    have e := e1.trans e2
    have get (f : Nat × Nat × Word) (mem : f ∈ _) := stores.holds f mem
    refine ⟨?_, ?_, call.canonical, ⟨rfl, ?_, run.thread, run.low, run.high⟩, os,
      chosen.version (ext := ext) (ptr := ptr) (k := 0) frame e high ?_ ?_
      (get (32, 8, ptr) (by field_mem)) (get (40, 8, 32) (by field_mem)) ?_ leaf ?_ ?_
      (get (60, 4, _) (by field_mem)), ?_⟩
    · have got := view (o := word 0) (n := 8) user saved.frame (by change 0 + 8 ≤ 32; decide)
      dsimp only at got
      rwa [show sp - word 16 + word 0 = sp - word 16 from BitVec.add_zero _] at got
    · have got := view (o := word 8) (n := 8) user saved.frame (by change 8 + 8 ≤ 32; decide)
      dsimp only at got
      rwa [← linkAt] at got
    · exact BitVec.sub_add_cancel _ _
    · have byte := get (0, 1, 1) (by field_mem)
      dsimp only at byte
      rw [show q + word 0 = q from BitVec.add_zero _] at byte
      exact byte_of_read (b := 1) byte
    · intro off mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact get (8, 8, _) (by field_mem)
      · exact get (16, 8, _) (by field_mem)
      exact get (24, 8, _) (by field_mem)
    · rw [show readLE m7 (q + 48) 8 = _ from get (48, 8, _) (by field_mem)]
      exact room
    · exact (frame.argument (len := 32) (leaf.mono fun _ h => h.2)).trans bytes
    · rw [key]
      exact byte_of_read (b := 0) (get (56, 1, 0) (by field_mem))
    refine (e.mono fun r mem => ⟨r, ?_, .refl r⟩).weaken (Nat.zero_le _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_append_left _ chosen.object
    exact List.mem_append_right _ mem

end BtcLean.Impl.ISA.X86.Taproot

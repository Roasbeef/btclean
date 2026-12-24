import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Spend.SignaturePush
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoStores

/-!
  # The blocks of pushEncoding on x86-64

  btcd builds the push of a signature before it removes it from the script.
  The routine allocates a buffer, writes the header and copies the signature.

  Checked claims:
  * The header is the one of the Script encoding.
  * The buffer is as large as the whole push, so it never grows.
-/

namespace BtcLean.Impl.ISA.X86.Push

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored word_value)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (signatureHeader signatureHeader_eq signatureHeader_length)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64PushEncodingBase

/-- The frame of the routine and the two argument slots that it writes. -/
abbrev layout : Layout := ⟨88, 24⟩

/-- The return address, the saved arguments and the size of the buffer. -/
abbrev args (link src : Word) (n total : Nat) : Fields :=
  [(88, 8, link), (96, 8, src), (104, 8, word n), (48, 8, word total)]

/-- The return offset of the allocation for a signature of `n` bytes. -/
def site (n : Nat) : Nat := if n ≤ 75 then 229 else if n ≤ 255 then 179 else 83

/-- The size of the header for a signature of `n` bytes. -/
def width (n : Nat) : Nat := if n ≤ 75 then 1 else if n ≤ 255 then 2 else 3

variable {p : Permissions} {H : GoHeap} {sp g link src buf : Word} {depth n total cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {sig : List UInt8}

private theorem size (k n : Nat) : word n + word k = word (k + n) := by
  rw [word, word, word, ← BitVec.ofNat_add, Nat.add_comm]

private theorem prologue (h : Kept p H layout sp g depth I start first [(88, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64PushEncoding)) (user : Canonical p)
    (run : Runs here (sp + word 88) g s) (ptr : s.regs 0 = src) (len : s.regs 3 = word n) :
    CheckedArrives p s fun u => Runs (here + 28) sp g u ∧ u.regs 3 = word n ∧
      Kept p H layout sp g depth I start first [(88, 8, link), (96, 8, src), (104, 8, word n)] 0
        u.mem := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 88) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 88).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 88 - 8 = sp + word 80 := by rw [word, word]; bv_decide
  have down : sp + word 80 - 80 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 80 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, len]
  refine h.put user code 104 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, ptr]
  refine h.put user code 96 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h [(88, 8, link), (96, 8, src), (104, 8, word n)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, len, h⟩

/-- The routine saves its arguments and asks for a buffer. -/
theorem reserve (h : Kept p H layout sp g depth I start first [(88, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64PushEncoding)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 88) g s) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word n) (limit : n ≤ 520) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start first (args link src n (width n + n)) 0 q ∧
      Enters btcdAMD64MakeSliceBase (here + word (site n)) sp g q u ∧
      u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = word 0 ∧ u.regs 1 = word (width n + n) := by
  refine arrives_bind (prologue h code user run ptr len) fun t ⟨run, r3, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  unfold width site
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [word_signed (by omega)]
  by_cases short : n ≤ 75
  · rw [ite_eq_left (by change decide (_ < (76 : Int)) = true; simp; omega), ite_eq_left short,
      ite_eq_left short]
    go_store user code h text run 48 8 (word (1 + n)) (by rw [r3]; exact size 1 n)
    go_forget h (args link src n (1 + n))
    go_step text run [r3]
    exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
      (by decide : here + 2342528 = btcdAMD64ByteTypeBase), rfl, size 1 n⟩
  rw [ite_eq_right (by change ¬decide (_ < (76 : Int)) = true; simp; omega), ite_eq_right short,
    ite_eq_right short]
  go_step text run [r3]
  rw [word_signed (by omega)]
  by_cases middle : n ≤ 255
  · rw [ite_eq_left (by change decide (_ ≤ (255 : Int)) = true; simp; omega), ite_eq_left middle,
      ite_eq_left middle]
    go_store user code h text run 48 8 (word (2 + n)) (by rw [r3]; exact size 2 n)
    go_forget h (args link src n (2 + n))
    go_step text run [r3]
    exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
      (by decide : here + 2342528 = btcdAMD64ByteTypeBase), rfl, size 2 n⟩
  rw [ite_eq_right (by change ¬decide (_ ≤ (255 : Int)) = true; simp; omega), ite_eq_right middle,
    ite_eq_right middle]
  go_step text run [r3]
  rw [word_signed (by omega), ite_eq_right (by
    change ¬decide ((65535 : Int) < _) = true
    simp
    omega)]
  go_store user code h text run 48 8 (word (3 + n)) (by rw [r3]; exact size 3 n)
  go_forget h (args link src n (3 + n))
  go_step text run [r3]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2342528 = btcdAMD64ByteTypeBase), rfl, size 3 n⟩

/-- The saved result slice during the copy. -/
abbrev result (link buf : Word) (total : Nat) : Fields :=
  [(88, 8, link), (72, 8, buf), (64, 8, word total), (56, 8, word total)]

/-- The routine saves the result slice and copies the signature after the
header. -/
theorem copy {k : Nat} (h : Kept p H layout sp g depth I start first (args link src n (k + n)) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64PushEncoding)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 247) sp g s) (base : s.regs 0 = buf)
    (head : s.regs 1 = word k) (len : s.regs 7 = word n) (cap : s.regs 2 = word (k + n)) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start s.mem
        (result link buf (k + n)) 0 q ∧
      Enters btcdAMD64MemmoveBase (here + 325) sp g q u ∧ u.regs 0 = buf + word k ∧
      u.regs 3 = src ∧ u.regs 1 = word n := by
  have h := h.rebase
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [head, len, cap, size n k, Nat.add_comm n k]
  rw [ite_eq_left (by simp)]
  go_store user code h text run 72 8 buf base
  go_store user code h text run 64 8 (word (k + n)) cap
  go_store user code h text run 56 8 (word (k + n)) rfl
  have srcAt : readLE _ (sp + 96) 8 = src := h.holds (96, 8, _) (by field_mem)
  go_forget h ((96, 8, src) :: result link buf (k + n))
  go_step text run [base, head, len, srcAt]
  refine ⟨h.get user 96 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _,
    h.forget fun _ => List.mem_cons_of_mem _,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

private theorem low (n : Nat) : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  simpa using word_byte n (i := 0) (by decide)

private theorem one {v : Word} {b : UInt8} (h : v.truncate 8 = b.toBitVec) (i : Nat)
    (hi : i < [b].length) : (v >>> (8 * i)).truncate 8 = [b][i].toBitVec := by
  obtain rfl : i = 0 := by simpa using hi
  exact h

/-- The routine writes the header of the Script encoding. -/
theorem fill (h : Kept p H layout sp g depth I start first (args link src sig.length total) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64PushEncoding)) (user : Canonical p)
    (run : Runs (here + word (site sig.length)) sp g s) (base : s.regs 0 = buf)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf total s.mem)
    (free : ∀ i, i < total → ¬H.live first (buf + word i)) (limit : sig.length ≤ 520)
    (all : total = width sig.length + sig.length) :
    CheckedArrives p s fun u => Runs (here + 247) sp g u ∧ u.regs 0 = buf ∧
      u.regs 1 = word (width sig.length) ∧ u.regs 7 = word sig.length ∧ u.regs 2 = word total ∧
      Kept p H layout sp g depth I start first (args link src sig.length total) cost u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I buf total u.mem ∧
      Stored buf (signatureHeader sig) u.mem := by
  have ex := code.1
  have text := code.now h.frame
  have none : Stored buf [] s.mem := fun i hi => absurd hi (Nat.not_lt_zero i)
  dsimp only at text ex
  rw [signatureHeader_eq limit]
  unfold width site at *
  refine from_pc run.pc ?_
  by_cases short : sig.length ≤ 75
  · rw [ite_eq_left short] at all ⊢
    rw [ite_eq_left short, ite_eq_left short]
    have lenAt : readLE s.mem (sp + 104) 8 = word sig.length := h.holds (104, 8, _) (by field_mem)
    go_step text run [lenAt]
    refine ⟨h.get user 104 8 (by decide), h.extend user code own free none [UInt8.ofNat sig.length]
      rfl (by rw [base]; exact (BitVec.add_zero _).symm) (one (low _))
      (by change 0 + 1 ≤ _; omega) (by omega) fun q h text own stored => ?_⟩
    have capAt : readLE q (sp + 48) 8 = word total := h.holds (48, 8, _) (by field_mem)
    go_step text 247 run [capAt]
    exact ⟨h.get user 48 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, base, rfl, rfl, rfl, h,
      own, stored⟩
  rw [ite_eq_right short] at all ⊢
  rw [ite_eq_right short, ite_eq_right short]
  by_cases middle : sig.length ≤ 255
  · rw [ite_eq_left middle] at all ⊢
    rw [ite_eq_left middle, ite_eq_left middle]
    x86_block text
    refine h.extend user code own free none [76] rfl (by simp [base, word]) (one (by decide))
      (by change 0 + 1 ≤ _; omega) (by omega) fun q h text own stored => ?_
    have lenAt : readLE q (sp + 104) 8 = word sig.length := h.holds (104, 8, _) (by field_mem)
    go_step text run [lenAt]
    refine ⟨h.get user 104 8 (by decide), h.extend user code own free stored
      [UInt8.ofNat sig.length] rfl (by rw [base]; rfl) (one (low _)) (by change 1 + 1 ≤ _; omega)
      (by omega) fun q h text own stored => ?_⟩
    have capAt : readLE q (sp + 48) 8 = word total := h.holds (48, 8, _) (by field_mem)
    go_step text 247 run [capAt]
    exact ⟨h.get user 48 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, base, rfl, rfl, rfl, h,
      own, stored⟩
  rw [ite_eq_right middle] at all ⊢
  rw [ite_eq_right middle, ite_eq_right middle]
  x86_block text
  refine h.extend user code own free none [77] rfl (by simp [base, word]) (one (by decide))
    (by change 0 + 1 ≤ _; omega) (by omega) fun q h text own stored => ?_
  have lenAt : readLE q (sp + 104) 8 = word sig.length := h.holds (104, 8, _) (by field_mem)
  go_step text run [lenAt]
  refine ⟨h.get user 104 8 (by decide), h.extend user code own free stored
    [UInt8.ofNat sig.length, UInt8.ofNat (sig.length / 256)] rfl (by rw [base]; rfl)
    (fun i hi => ?_) (by change 1 + 2 ≤ _; omega) (by omega) fun q h text own stored => ?_⟩
  · have two : i < 2 := hi
    interval_cases i
    · exact low _
    exact word_byte sig.length (i := 1) (by decide)
  have capAt : readLE q (sp + 48) 8 = word total := h.holds (48, 8, _) (by field_mem)
  go_step text 247 run [capAt]
  exact ⟨h.get user 48 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, base, rfl, rfl, rfl, h,
    own, stored⟩

/-- The routine returns the buffer. -/
theorem leave (h : Kept p H layout sp g depth I start first (result link buf total) cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushEncoding)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 325) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 96) g u ∧
      u.regs 0 = buf ∧ u.regs 3 = word total ∧ u.regs 1 = word total ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 72) 8 = buf := h.holds (72, 8, _) (by field_mem)
  have lenAt : readLE s.mem (sp + 56) 8 = word total := h.holds (56, 8, _) (by field_mem)
  have roomAt : readLE s.mem (sp + 64) 8 = word total := h.holds (64, 8, _) (by field_mem)
  have link' : readLE s.mem (sp + 88#64) 8 = link := h.holds (88, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt, lenAt, roomAt, link']
  exact ⟨h.get user 72 8 (by decide), h.get user 56 8 (by decide), h.get user 64 8 (by decide),
    h.get user 80 8 (by decide), h.get user 88 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, by and_intros <;> trivial⟩

end BtcLean.Impl.ISA.X86.Push

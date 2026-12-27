import BtcLean.Impl.ISA.RV64.Chain.ReadParse
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Done
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Regs
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Saved
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
  # The start and the end of Core's script reader

  Checked claims:
  * `readStart`: the prologue saves the registers and empties the vector.
  * `readFinish`: after the copy the cursor moves behind the data.
  * `readEnd`: the function returns with the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d : Word} {c e : Nat} {old bytes data : List UInt8} {m mid heap : Memory}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The prologue saves the registers and empties the vector. -/
theorem readStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (site : ReadSite p H r ptr b c old bytes m) :
    Leads p lib ⟨coreRV64GetScriptOpBase, r, m⟩
      (Reached (coreRV64GetScriptOpBase + 56#64) fun u heap =>
        ReadRegs cell r u ∧ u 11 = ptr + BitVec.ofNat 64 bytes.length ∧ ReadSaved p lib cell r heap
          ∧
        Changes [(r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] m heap ∧
        readLE heap (r 10) 8 = ptr ∧ readLE heap (r 12) 4 = 0xff#64 ∧
        ByteVector p H (r 13) [] b c heap) := by
  have nonnull := site.nonnull host
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, small, vector, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  obtain ⟨first, last, edge, fit, _⟩ := id vector
  have code' := code .getScriptOp
  rv_run code' 56
  refine leads_branch (fun yes => absurd yes nonnull) fun _ => ?_
  rv_run code' 56
  have known (heap : Memory) (saved : ReadSaved p lib cell r heap)
      (changes : Changes [(r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] m heap)
      (mark : readLE heap (r 12) 4 = 0xff#64) (first : readLE heap (r 13) 8 = b)
      (last : readLE heap (r 13 + 8#64) 8 = b) (edge : readLE heap (r 13 + 16#64) 8 =
        b + BitVec.ofNat 64 c) : ReadSaved p lib cell r heap ∧
        Changes [(r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] m heap ∧
        readLE heap (r 10) 8 = ptr ∧ readLE heap (r 12) 4 = 0xff#64 ∧
        ByteVector p H (r 13) [] b c heap := by
    refine ⟨saved, changes, by rv_fact, mark, first, ?_, edge, Nat.zero_le _, vector.small,
      vector.wrap, vector.own, ?_, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    · rw [last]
      exact (BitVec.add_zero b).symm
    · have own : ∀ q ∈ [(r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)], H.Owned m q.1 q.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨opcodeTaken, objectTaken, stackTaken⟩
      rw [(Heap.same changes own).2.1]
      exact vector.live
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine reached ⟨?_, by rv_fact, known _ ?_ (by region) (by rv_fact; rfl) (by rv_fact) ?_
      (by rv_fact)⟩
    · constructor <;> rv_fact
    · constructor <;> rv_fact
    · rw [← yes]
      rv_fact
  · rv_run code' 56
    refine reached ⟨?_, by rv_fact, known _ ?_ (by region) (by rv_fact; rfl) (by rv_fact)
      (by rv_fact) (by rv_fact)⟩
    · constructor <;> rv_fact
    · constructor <;> rv_fact
/-- What the function returns. -/
def ReadBack (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (ptr b : Word) (c : Nat)
    (bytes : List UInt8) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64GetScriptOpBase, r, m⟩ (readRanges r b c) fun q heap =>
    ∃ data d e gone, TokenRead p H r ptr b c bytes m data d e gone (q 10) heap

set_option maxRecDepth 65536 in
/-- The epilogue. -/
theorem readEnd (site : ReadSite p H r ptr b c old bytes m) (saved : ReadSaved p lib cell r heap)
    (regs : ReadRegs cell r u)
    (done : TokenRead p H r ptr b c bytes m data d e gone (u 10) heap) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 222#64, u, heap⟩ (ReadBack p H r ptr b c bytes m) := by
  have link := site.link
  have stack := site.stack
  obtain ⟨u2, u8, u12, u13, u18, kept⟩ := regs
  have code' := saved.code .getScriptOp
  obtain ⟨host, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  rv_run code'
  rv_run code'
  refine handed_back (out := fun q heap => ∃ data d e gone,
    TokenRead p H r ptr b c bytes m data d e gone (q 10) heap) link rfl ?_ ?_ done.keeps
    ⟨data, d, e, gone, ?_⟩
  · rv_fact
  · rv_keeps
  · simpa only [↓readPut] using done

set_option maxRecDepth 65536 in
/-- The function moves the cursor behind the data and stores the opcode. -/
theorem readFinish {op : UInt8} {tail : List UInt8} {k n : Nat}
    (site : ReadSite p H r ptr b c old bytes m) (saved : ReadSaved p lib cell r heap)
    (regs : ReadRegs cell r u) (shape : bytes = op :: tail) (load : Core.Payload op tail k n)
    (fits : n ≤ (tail.drop k).length) (u9 : u 9 = ptr + BitVec.ofNat 64 (1 + k))
    (u19 : u 19 = BitVec.ofNat 64 op.toNat) (u20 : u 20 = BitVec.ofNat 64 n)
    (vector : ByteVector p H (r 13) ((tail.drop k).take n) d e heap)
    (step : Since H gone (readRanges r b c) n m heap) (back : ∀ g ∈ gone, g = (b, c) ∧ 0 < c)
    (block : (d = b ∧ e = c) ∨ Unused H m (d, e)) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 182#64, u, heap⟩ (ReadBack p H r ptr b c bytes m) := by
  have site' := site
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site'
  obtain ⟨u2, u8, u12, u13, u18, kept⟩ := id regs
  have code' := saved.code .getScriptOp
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  have count : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fits]
  have low : op.toNat < 2 ^ 32 := lt_of_lt_of_le op.toNat_lt (by decide)
  rv_run code' 222
  refine leads_pause (known := fun out => Changes [(r 10, 8), (r 12, 4)] heap out ∧
    readLE out (r 10) 8 = ptr + word (1 + k) + word n ∧ readLE out (r 12) 4 = word op.toNat)
    ⟨by region, ?_, ?_⟩ ?_
  · rw [BitVec.add_assoc]
    rv_fact
  · rv_fact
    simp only [BitVec.ushiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rintro out ⟨stores, cursorOut, opcodeOut⟩
  have outside {x : Word} {j : Nat} (gap : Apart (b, c) (x, j)) :
      ∀ i < j, Outside gone (x + word i) := fun i lt => outside_iff.mpr fun g mem hit => by
    rw [(back g mem).1] at hit
    exact gap _ hit (hits_offset lt)
  have own : ∀ q ∈ [(r 10, 8), (r 12, 4)], H.Owned heap q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun i lt => step.used _ (cursorTaken i lt) (outside blockCursor i lt),
      fun i lt => step.used _ (opcodeTaken i lt) (outside blockOpcode i lt)⟩
  have mine : H.Owned heap (r 13) 24 := fun i lt =>
    step.used _ (objectTaken i lt) (outside blockObject i lt)
  have last := Since.changes stores own
  have away {x : Word} {j : Nat} (old : Apart (b, c) (x, j)) (taken : H.Owned m x j) :
      Apart (x, j) (d, e) := by
    rcases block with ⟨rfl, rfl⟩ | new
    · exact old.symm
    · exact (new.apart taken).symm
  have vector := vector.moved last mine (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨two, three⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨away blockCursor cursorTaken, away blockOpcode opcodeTaken⟩)
  have same := changes_frozen (p := p) stores (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨cursor.write, opcode.write⟩)
  have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy stores (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩)) (fixed_copy same guardFixed)
  refine readEnd (data := (tail.drop k).take n) (d := d) (e := e) (gone := gone) site saved ?_
    ⟨vector, ?_, back, block, ?_, ?_⟩
  · constructor <;> rv_fact
  · rw [count]
    refine step.after last ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl ⟨_, by simp [readRanges], .refl⟩, .inl ⟨_, by simp [readRanges], .refl⟩⟩
  · intro t rest eq
    rw [shape, Scan.read, load.2.2.2, ite_eq_left fits] at eq
    cases eq
    rfl
  · rw [cursorOut, opcodeOut, shape]
    exact load.complete fits

end BtcLean.Impl.ISA.RV64.Chain

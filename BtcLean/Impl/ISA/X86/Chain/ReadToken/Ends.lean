import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Done
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Frame
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Regs

/-!
  # The start and the end of Core's script reader on x86-64

  Checked claims:
  * `readStart`: the prologue saves the registers and empties the vector.
  * `readFinish`: after the copy the cursor moves behind the data.
  * `readEnd`: the function returns with the caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt Since Unused changes_copy changes_frozen
  taken_part tokenData)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {f g : Flags} {ptr b d : Word} {c e : Nat} {old bytes data : List UInt8} {m heap : Memory}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The prologue saves the registers and empties the vector. -/
theorem readStart (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (site : ReadSite p H r ptr b c old bytes m) :
    Leads p lib ⟨coreAMD64GetScriptOpBase, r, f, m, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 72#64) fs fun u heap =>
        ReadRegs r u ∧ u 0 = ptr + BitVec.ofNat 64 bytes.length ∧ ReadFrame p fs r m heap ∧
        Changes [(r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] m heap ∧
        readLE heap (r 7) 8 = ptr ∧ readLE heap (r 2) 4 = 0xff#64 ∧
        ByteVector (user p) H (r 1) [] b c heap) := by
  have nonnull := site.nonnull host
  obtain ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, small, vector, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨first, last, edge, fit, _, _, _, _, _⟩ := vector
  have code' := code .getScriptOp
  have known (heap : Memory) (frame : ReadFrame p fs r m heap)
      (changes : Changes [(r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] m heap)
      (mark : readLE heap (r 2) 4 = 0xff#64) (first : readLE heap (r 1) 8 = b)
      (last : readLE heap (r 1 + 8#64) 8 = b)
      (edge : readLE heap (r 1 + 16#64) 8 = b + BitVec.ofNat 64 c) : ReadFrame p fs r m heap ∧
        Changes [(r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] m heap ∧
        readLE heap (r 7) 8 = ptr ∧ readLE heap (r 2) 4 = 0xff#64 ∧
        ByteVector (user p) H (r 1) [] b c heap := by
    refine ⟨frame, changes, by x_fact, mark, first, ?_, edge, Nat.zero_le _, vector.small,
      vector.wrap, vector.own, ?_, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    · rw [last]
      exact (BitVec.add_zero b).symm
    · have own : ∀ q ∈ [(r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)], H.Owned m q.1 q.2 := by
        simpa using ⟨opcodeTaken, objectTaken, taken_part stackTaken (.head (by decide))⟩
      rw [(Heap.same changes own).2.1]
      exact vector.live
  x_run code' 72
  refine leads_branch (fun yes => absurd yes nonnull) fun _ => ?_
  x_run code' 72
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine reached ⟨?_, by x_fact, known _ ?_ (by region) (by x_fact; rfl)
      (by x_fact) ?_ (by x_fact)⟩
    · constructor <;> x_fact
    · constructor <;> x_fact
    · rw [yes] at last
      x_fact
  · x_run code' 72
    refine reached ⟨?_, by x_fact, known _ ?_ (by region) (by x_fact; rfl)
      (by x_fact) (by x_fact)
      (by x_fact)⟩
    · constructor <;> x_fact
    · constructor <;> x_fact

/-- What the function returns. -/
def ReadBack (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (f : Flags)
    (fs ptr b : Word) (c : Nat) (bytes : List UInt8) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64GetScriptOpBase, r, f, m, fs⟩ (readRanges r b c) fun q heap =>
    ∃ data d e gone, TokenRead p H r ptr b c bytes m data d e gone (q 0) heap

set_option maxRecDepth 65536 in
/-- The epilogue. -/
theorem readEnd (host : Host p lib fs) (site : ReadSite p H r ptr b c old bytes m)
    (frame : ReadFrame p fs r m heap) (regs : ReadRegs r u)
    (done : TokenRead p H r ptr b c bytes m data d e gone (u 0) heap) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 322#64, u, g, heap, fs⟩
      (ReadBack p H r f fs ptr b c bytes m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  obtain ⟨u4, u5, u12, u3, df⟩ := regs
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getScriptOp
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) done.keeps
    ⟨data, d, e, gone, ?_⟩
  simpa only [↓readPut] using done

set_option maxRecDepth 65536 in
/-- The function moves the cursor behind the data and stores the opcode. -/
theorem readFinish {op : UInt8} {tail : List UInt8} {k n : Nat} (host : Host p lib fs)
    (site : ReadSite p H r ptr b c old bytes m) (frame : ReadFrame p fs r m heap)
    (regs : ReadRegs r u) (shape : bytes = op :: tail) (load : Core.Payload op tail k n)
    (fits : n ≤ (tail.drop k).length) (u13 : u 13 = ptr + BitVec.ofNat 64 (1 + k))
    (u14 : u 14 = BitVec.ofNat 64 op.toNat) (u15 : u 15 = BitVec.ofNat 64 n)
    (vector : ByteVector (user p) H (r 1) ((tail.drop k).take n) d e heap)
    (step : Since H gone (readRanges r b c) n m heap) (gone_ : ∀ g ∈ gone, g = (b, c) ∧ 0 < c)
    (block : (d = b ∧ e = c) ∨ Unused H m (d, e)) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 262#64, u, g, heap, fs⟩
      (ReadBack p H r f fs ptr b c bytes m) := by
  have ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have ⟨u4, u5, u12, u3, df'⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have count : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fits]
  have low : op.toNat < 2 ^ 32 := lt_of_lt_of_le op.toNat_lt (by decide)
  have code' := frame.code .getScriptOp
  x_run code' 322
  refine leads_pause (known := fun out => Changes [(r 7, 8), (r 2, 4)] heap out ∧
    readLE out (r 7) 8 = ptr + word (1 + k) + word n ∧ readLE out (r 2) 4 = word op.toNat)
    ⟨by region, ?_, ?_⟩ ?_
  · rw [BitVec.add_assoc]
    x_fact
  · x_fact
    simp only [BitVec.ushiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rintro out ⟨stores, cursorOut, opcodeOut⟩
  have outside {x : Word} {j : Nat} (gap : Apart (b, c) (x, j)) :
      ∀ i < j, Outside gone (x + word i) := fun i lt => outside_iff.mpr fun g mem hit => by
    rw [(gone_ g mem).1] at hit
    exact gap _ hit (hits_offset lt)
  have own : ∀ q ∈ [(r 7, 8), (r 2, 4)], H.Owned heap q.1 q.2 := by
    simpa using ⟨fun i lt => step.used _ (cursorTaken i lt) (outside blockCursor i lt),
      fun i lt => step.used _ (opcodeTaken i lt) (outside blockOpcode i lt)⟩
  have mine : H.Owned heap (r 1) 24 := fun i lt =>
    step.used _ (objectTaken i lt) (outside blockObject i lt)
  have last := Since.changes stores own
  have away {x : Word} {j : Nat} (old : Apart (b, c) (x, j)) (taken : H.Owned m x j) :
      Apart (x, j) (d, e) := by
    rcases block with ⟨rfl, rfl⟩ | new
    · exact old.symm
    · exact (new.apart taken).symm
  have vector := vector.moved last mine (by simpa using ⟨two, three⟩) (by
    simpa using ⟨away blockCursor cursorTaken, away blockOpcode opcodeTaken⟩)
  have same := changes_frozen (p := user p) stores (by
    simpa using ⟨cursor.write, opcode.write⟩)
  have frame := frame.copied host same (changes_copy stores (by
    simpa using ⟨by region, by region⟩))
  refine readEnd (data := (tail.drop k).take n) (d := d) (e := e) (gone := gone) host site frame ?_
    ⟨vector, ?_, gone_, block, ?_, ?_⟩
  · constructor <;> x_fact
  · rw [count]
    refine step.after last ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl ⟨_, by simp [readRanges], .refl⟩, .inl ⟨_, by simp [readRanges], .refl⟩⟩
  · rw [tokenData, shape, Scan.read, load.2.2.2, ite_eq_left fits]
  · rw [cursorOut, opcodeOut, shape]
    exact load.complete fits

end BtcLean.Impl.ISA.X86.Chain

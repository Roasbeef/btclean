import BtcLean.Impl.ISA.RV64.ExecutePushPath
import BtcLean.Impl.ISA.RV64.ExecuteReadFirst
import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame

/-!
  # Initial RV64 data push layout

  The dispatcher reserves the first 48 bytes below the parser
  frame. The rest of the frame needed by executeOpcode and the
  dispatcher lies in already accessible parser storage.

  Checked claims:
  * The two nested frames and argument slots fit the supplied regions.
  * The returned engine and its main stack allocation supply the
    empty stack, capacity, barrier separation and item access.
  * The first Step call sees no Taproot context, conditional frames
    or minimal-data flag.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {old pair main alt script len sigCap ra capacity a : Word} {n : Nat}
  {live : Word → Prop} {allow : Word → Prop}

/-- The dispatcher restores the initial Step stack pointer after
both nested frames have been released. -/
theorem pushTop (old : Word) : dispatchBase old + 176 = base old := by
  rw [← opcode_top old, ← dispatch_top old, BitVec.add_assoc]
  rfl

private theorem aboveDispatch {i : Nat} (lo : 48 ≤ i) :
    dispatchBase old + word i = child old + word (i - 48) := by
  have top : dispatchBase old + 48 = child old := by rw [dispatchBase, BitVec.add_assoc]; simp
  conv => rhs; lhs; rw [← top]
  rw [BitVec.add_assoc]
  apply congrArg (fun x => dispatchBase old + x)
  change BitVec.ofNat 64 i = BitVec.ofNat 64 48 + _
  rw [word, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]

/-- The parser frame and the dispatcher's lower slots cover all
208 bytes needed by both nested methods and their argument spills. -/
theorem pushRegion (low : Span allow (dispatchBase old) 136)
    (high : Span allow (child old) 248) : Span allow (dispatchBase old) 208 := by
  constructor
  · have := low.1
    have := high.1
    have top : dispatchBase old + 48 = child old := by rw [dispatchBase, BitVec.add_assoc]; simp
    have eq := congrArg BitVec.toNat top
    rw [BitVec.toNat_add] at eq
    change ((dispatchBase old).toNat + 48) % 2 ^ 64 = _ at eq
    omega
  intro i hi
  by_cases ge : 48 ≤ i
  · change allow (dispatchBase old + word i)
    rw [aboveDispatch ge]
    exact high.2 _ (by omega)
  exact low.2 i (by omega)

/-- A region outside both prior frames misses all 208 bytes of
the opcode and dispatcher frame area. -/
theorem pushApart (low : DisjointRead (dispatchBase old) 136 a n)
    (clear : Clear old a n) : DisjointRead (dispatchBase old) 208 a n := by
  apply DisjointRead.flip
  intro i hi
  by_cases ge : 48 ≤ i
  · change n ≤ (dispatchBase old + word i - a).toNat
    rw [aboveDispatch ge]
    exact clear.2.1.flip _ (by omega)
  exact low.flip i (by omega)

/-- The fresh engine and main allocation supply the capacity and
memory permissions for pushing into the first stack slot. -/
theorem pushStackOfReturn
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    PushStack p (dispatchBase old) vm main 0 1003 := by
  have engine := (returnedFrame success).engine
  have items := success.2.2.2.2.2.2.2.1
  have flag := pushApart (frame.outside _ _ env.protectedFlag env.separate)
    (free _ _ env.protectedFlag env.separate)
  exact ⟨pushRegion frame.read ctx.access.layout.read,
    pushRegion frame.write ctx.access.layout.write, frame.aligned, engine.1.2.1, engine.2.1,
    engine.2.2.1, by decide, items.2.1, items.2.2.1,
    pushApart frame.engine clear, by simpa using array.storeField 0 208 (by decide),
    (items.apart (engine.protectedSpan.mono fun _ h => Or.inl h)).flip,
    env.flag, flag, engine.apart env.protectedFlag,
    items.apart (env.protectedFlag.mono fun _ h => Or.inl (Or.inl h))⟩

/-- The first Step sees the empty main stack, nil Taproot context,
zero conditional depth and disabled MINIMALDATA of the returned engine. -/
theorem AtStep.pushContext {u : State}
    (entry : AtStep s.mem (base old) vm ra g u)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (apart : DisjointRead (base old) 296 vm 440) :
    SliceAt u.mem (vm + 288) main 0 1003 ∧
    readLE u.mem (vm + 424) 8 = 0 ∧ readLE u.mem (vm + 360) 8 = 0 ∧
    readLE u.mem (vm + 312) 1 = 0 := by
  have data := returnedFrame success
  have frame : Framed s.mem u.mem (base old) 296 := by
    rw [entry.2.2.2.2.2]
    exact saved_framed _ _ _ _
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE u.mem (vm + off) n = readLE s.mem (vm + off) n :=
    frame _ _ (by simpa using apart.field off.toNat n fits)
  constructor
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep]
    simpa only [SliceAt, BitVec.add_assoc] using success.headers.2.2.1
  simp (disch := decide) only [keep, data.bytes.read, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

end BtcLean.Impl.ISA.RV64.Execute

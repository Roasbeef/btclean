import BtcLean.Impl.ISA.X86.ExecutePushStage
import BtcLean.Impl.ISA.Spend.InitialPushSequence

/-!
  # The last return to x86-64 Step after a sequence of pushes

  The last opcode has returned to the aggregate stack check.
  The tokenizer is exhausted and the opcode index still names
  this last push. No end-of-script processing has happened yet.

  Checked claims:
  * A nonempty final item retains its position after an initial nil slice.
  * Through the first excess item, a completed sequence has the exact
    depth and items, exhausted cursor, zero charge and last token on top.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

/-- At the return to Step, the main stack contains all pushed
slices in execution order. The last opcode and its stack slot
have index one less than the token count. -/
structure PushResult (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8) (cap : Nat)
    (tokens : List Script.Token) (s : State) : Prop where
  /-- Step has received a nil error and restored its registers. -/
  back : s.pc = btcdAMD64EngineStepBase + 331 ∧ s.regs 4 = child old + 128 ∧
    s.regs 5 = child old + 368 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧
    s.regs 47 = 0 ∧ s.regs 0 = 0 ∧ s.regs 3 = 0
  /-- The original receiver, links and frame pointers remain saved. -/
  saved : SavedCalls s.mem (child old) vm bp ra
  /-- Protected memory retains its original values. -/
  kept : Preserved live old 296 m s.mem
  /-- The same script is active, with empty conditional and alternate stacks. -/
  context : PushContext s.mem vm index
  /-- The tokenizer has reached the end of the selected script. -/
  input : Input s.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes bytes.length cap
  /-- The error data word remains zero. -/
  err : readLE s.mem (vm + 256) 8 = 0
  /-- The tokenizer ordinal names the final token. -/
  current : (readLE s.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 (tokens.length - 1)
  /-- The engine ordinal has not yet advanced past that token. -/
  position : readLE s.mem (vm + 160) 8 = word (tokens.length - 1)
  /-- No push has charged the operation counter. -/
  charged : readLE s.mem (vm + 376) 8 = 0
  /-- Each token added one entry to the main stack. -/
  header : SliceAt s.mem (vm + 288) main (word tokens.length) (word 1003)
  /-- All items retain their original headers and payloads. -/
  items : PushItems p s.mem main data bytes.length cap tokens
  /-- The final token is on top and starts one encoding before the script end. -/
  top : ∃ token, tokens.getLast? = some token ∧
    (0 < token.data.length ∧ token.data.length ≤ 520) ∧
    Spend.pushTruth tokens = Script.castToBool token.data ∧
    PushItem p s.mem main data bytes.length (bytes.length - token.byteSize) cap
      (tokens.length - 1) token

/-- The final token is the nonempty item in the last stack
slot, including when the first token was a nil signature. -/
theorem PushStage.resultInitialThrough
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens [] w)
    (seq : Spend.InitialPushSequence bytes tokens)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (apart : DisjointRead (child old) 440 vm 440) (depth : tokens.length ≤ 1001) :
    PushResult p live m old fs vm main bp ra g data index bytes cap tokens w := by
  obtain ⟨items, prior, token, t, u, rfl, tls, thread, context, path, _, post⟩ := stage
  have width : pushWidth prior + token.byteSize = bytes.length := by
    rw [← pushWidth_append, pushWidth, ← seq.readAll]
    exact seq.parses
  have len : (prior ++ [token]).length = prior.length + 1 := by simp
  have slot : PushSpace p (child old) vm main data bytes.length prior.length 1003 :=
    { space with room := by omega }
  have fields := post.done.context path slot apart context
  obtain ⟨pc, stack, base, g', fs', lo, hi, nil, val, _, header, _⟩ := post.done.back
  refine ⟨⟨pc, stack, base, g'.trans thread, fs'.trans tls, lo, hi, nil, val⟩,
    post.saved, post.kept, fields, ?_, post.err, ?_, ?_, post.done.charged, ?_, items,
    token, by simp, seq.lastBounds (key := token) (by simp), by simp [Spend.pushTruth], ?_⟩
  · rw [← width]
    exact post.done.next
  · rw [len, Nat.add_sub_cancel, post.done.index, word, BitVec.truncate,
      BitVec.setWidth_ofNat_of_le (by decide)]
  · rw [len, Nat.add_sub_cancel]
    exact post.done.position
  · rw [len]
    exact header
  rw [len, Nat.add_sub_cancel, show bytes.length - token.byteSize = pushWidth prior by omega]
  exact post.item

/-- The complete stack, indices and cursor are available after
dispatch, including when the last push just exceeded the limit. -/
theorem PushStage.resultThrough
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens [] w)
    (seq : Spend.PushSequence bytes tokens)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (apart : DisjointRead (child old) 440 vm 440) (depth : tokens.length ≤ 1001) :
    PushResult p live m old fs vm main bp ra g data index bytes cap tokens w := by
  exact PushStage.resultInitialThrough stage (.inl seq) space apart depth

/-- A final return on a complete sequence has an exhausted cursor,
all slots intact and the last push at the top of the main stack. -/
theorem PushStage.result
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens [] w)
    (seq : Spend.PushSequence bytes tokens)
    (space : PushSpace p (child old) vm main data bytes.length 0 1003)
    (apart : DisjointRead (child old) 440 vm 440) (depth : tokens.length ≤ 1000) :
    PushResult p live m old fs vm main bp ra g data index bytes cap tokens w :=
  stage.resultThrough seq space apart (depth.trans (by decide))

end BtcLean.Impl.ISA.X86.Execute

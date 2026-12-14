import BtcLean.Impl.ISA.X86.ExecuteDupRead

/-!
  # The x86-64 handler entry for a counted opcode

  Checked claims:
  * The charged count and both opcode-call links are present at the
    handler's entry, before any handler instructions execute.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

variable {byte : UInt8}

/-- The checked jump reaches the selected handler with no immediate
data, the operation charged and the main stack still untouched. -/
structure AtCounted (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (pos cap d count : Nat) (ordinal : Word) (byte : UInt8) (t u w : State) : Prop where
  /-- The indexed branch uses the byte read by the tokenizer. -/
  handler : Handler (nopStoresAt (nopInspect u.mem (child old)) (child old) vm (count + 1))
    (child old) fs vm g byte w
  /-- The engine still selects the same script. -/
  context : PushContext w.mem vm index
  /-- The flags, P2SH marker and witness pointer are unchanged. -/
  control : PushControl vm t.mem w.mem
  /-- The tokenizer has advanced one byte without an error. -/
  next : Input w.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes (pos + 1) cap
  /-- The second word of the error interface is still nil. -/
  err : readLE w.mem (vm + 256) 8 = 0
  /-- The tokenizer's ordinal names this opcode. -/
  current : (readLE w.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32
  /-- Step has yet to advance the engine's index. -/
  position : readLE w.mem (vm + 160) 8 = ordinal
  /-- The operation count has increased by one. -/
  charged : readLE w.mem (vm + 376) 8 = word (count + 1)
  /-- The original stack allocation and depth are unchanged. -/
  header : SliceAt w.mem (vm + 288) main (word d) (word 1003)
  /-- Every occupied slot still has its original bytes. -/
  previous : ∀ off k : Nat, off + k ≤ 24 * d →
    readLE w.mem (main + word off) k = readLE t.mem (main + word off) k
  /-- The enclosing callers have valid links and receiver. -/
  saved : SavedCalls w.mem (child old) vm bp ra
  /-- Protected bytes refer to the original constructor input. -/
  kept : Preserved live old 296 m w.mem

/-- The opcode and dispatch frames contain the two checked return
links and their saved frame pointers. -/
theorem AtCounted.links
    (h : AtCounted live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal byte t u w) (gap : DisjointRead (child old) 440 vm 440) :
    readLE w.mem (child old + 32) 8 = child old + 112 ∧
    readLE w.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE w.mem (child old + 112) 8 = child old + 368 ∧
    readLE w.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := h.handler
  rw [mem]
  exact (nopOutputAt_links (count + 1) gap u.mem).2

end BtcLean.Impl.ISA.X86.Execute

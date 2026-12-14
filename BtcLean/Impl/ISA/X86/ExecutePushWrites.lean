import BtcLean.Impl.ISA.X86.ExecutePushIteration

/-!
  # Untouched memory across x86-64 data pushes

  Checked claims:
  * A successful push writes only inside the current frame, tokenizer,
    stack header count and stack array.
  * The next call to Step may also update the opcode position.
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

/-- Reads outside the frame, stack array, ordinal, tokenizer and
depth are unchanged across any number of data pushes. -/
def PushFrame (sp vm main : Word) (m out : Memory) : Prop :=
  ∀ a n, DisjointRead sp 440 a n → DisjointRead main (24 * 1003) a n →
    DisjointRead (vm + 160) 8 a n → DisjointRead (vm + 176) 88 a n →
    DisjointRead (vm + 296) 8 a n → readLE out a n = readLE m a n

/-- The same read remains intact across two successive segments. -/
theorem PushFrame.trans {heap : Memory}
    (first : PushFrame sp vm main m heap) (last : PushFrame sp vm main heap out) :
    PushFrame sp vm main m out :=
  fun a n f b i t d => (last a n f b i t d).trans (first a n f b i t d)

/-- Frame writes establishing the first Step leave these reads intact. -/
theorem PushFrame.start (frame : Framed m out sp 440) : PushFrame sp vm main m out :=
  fun a n h _ _ _ _ => frame a n h

/-- Reentering Step only updates the opcode position and saved link. -/
theorem PushFrame.again (m : Memory) (sp vm main ordinal : Word) :
    PushFrame sp vm main m (repeatCall m sp vm ordinal) := by
  intro a n frame _ pos _ _
  rw [repeatCall]
  exact ((frame.storeField 376 8 (by decide)).read_store _ _).trans (pos.read_store _ _)

/-- The reader, opcode dispatch and slice publication preserve
all reads outside their write regions. -/
theorem PushedSlice.frame
    (done : PushedSlice p t sp vm main data bytes pos cap d 1003 token ordinal count u w)
    (read : ReadOpcode p t sp vm data bytes pos cap token rest ordinal count u)
    (room : d < 1003) : PushFrame sp vm main t.mem w.mem := by
  intro a n frame array _ tokenizer depth
  have low : DisjointRead sp 152 a n := fun i hi => le_trans (by decide) (frame i hi)
  rw [done.back.2.2.2.2.2.2.2.2.2.1]
  exact (pushMemory_read (d := d) (main := main) low depth
    (array.storeField (24 * d) 24 (by omega)) _ _ _ _).trans (read.kept frame tokenizer)

end BtcLean.Impl.ISA.X86.Execute

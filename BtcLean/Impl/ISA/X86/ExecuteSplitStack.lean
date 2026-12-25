import BtcLean.Impl.ISA.Spend.SplitPush
import BtcLean.Impl.ISA.X86.ExecuteSwitch

/-!
  # A two-item stack from separate x86-64 btcd scripts

  Checked claims:
  * The second token starts at position zero, independently of the first.
  * At the opcode return both stack slots refer to their own script bytes,
    and the depth is two.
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

variable {sig : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- At the second return into Step, the original unlocking item and
the locking item both point into the supplied script slices. -/
structure SplitStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main bp ra script sigCap data capacity : Word) (sig pk : List UInt8)
    (first second : Script.Token) (t u w : State) : Prop where
  /-- The locking script was read from its first byte through exhaustion. -/
  read : ReadOpcode p t (child old) vm data pk 0 capacity.toNat second [] 0 0 u
  /-- The checked path from executeOpcode returned to Step. -/
  run : CheckedTrace p u w
  /-- The locking payload occupies slot one and the depth is now two. -/
  post : PushAfter p live m old vm main bp ra data pk 0 capacity.toNat 1 second 0 0 t u w
  /-- The previous item survives in slot zero. -/
  prior : PushItem p w.mem main script sig.length 0 sigCap.toNat 0 first
  /-- The ordinary locking script is still selected. -/
  plain : Plain w.mem vm 1
  /-- The final check supports a stack with more than one element. -/
  clean : CleanOff w.mem vm
  /-- There are no open conditionals or alternate items. -/
  context : PushContext w.mem vm 1

/-- Starting from the switched Step, the real token read, dispatch
and append place both payloads on the same stack. -/
theorem PushReady.splitStack
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat 1 0 0 t)
    (plain : Plain t.mem vm 1) (clean : CleanOff t.mem vm)
    (item : PushItem p t.mem main script sig.length 0 sigCap.toNat 0 first)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (src : ParseInput p live m old (r 14) script sigCap sig)
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (seq : Spend.PushSequence pk [second]) (bound : pk.length ≤ 10000) :
    ∃ u w, SplitStack p live m old vm main (r 5) ra script sigCap (r 0) (r 1)
      sig pk first second t u w := by
  obtain ⟨_, read, push, _, limit⟩ := seq.singleRead
  obtain ⟨_, _, u, path, _, w, trace, _, last, post⟩ :=
    ready.push (.of h) env images image ctx code free clear outside (by decide) bound read push
      limit
  have space := PushSpace.ofReturned (.of h) env image ctx outside
  have slot := space.away.storeField 24 24 (by decide)
  obtain ⟨fields, control⟩ := post.done.fields path slot (separate clear) ready.context
  obtain ⟨idx, size, _, _, tap, _⟩ := id fields
  obtain ⟨_, _, marker, witness, _⟩ := plain
  have saved := item.keep src ready.kept post.kept post.done.previous
  refine ⟨u, w, path, trace.tail last, post, saved,
    ⟨idx, size, control.2.1.trans marker, control.2.2.trans witness, tap⟩, ?_, fields⟩
  rw [CleanOff, control.1]
  exact clean

end BtcLean.Impl.ISA.X86.Execute

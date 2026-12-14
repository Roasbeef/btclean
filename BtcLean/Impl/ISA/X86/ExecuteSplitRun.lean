import BtcLean.Impl.ISA.X86.ExecuteSplitReturn

/-!
  # Two separate scripts through the x86-64 btcd execution loop

  Checked claims:
  * The first alternate-stack conversion precedes the locking script
    call with one inherited item.
  * The ordinary linked return uses the truth value of the second item.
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

/-- The first conversion keeps the receiver and script headers live.
The later calls are required at the reached locking Step with depth one. -/
def SplitPushCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm pair main bp ra g : Word) (start : State) : Prop :=
  ∃ during, SwitchLive live during old vm pair main ∧ Runtime p respond during start ∧
    ∀ u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u →
      u.pc = btcdAMD64EngineStepBase → readLE u.mem (vm + 152) 8 = 1 →
      readLE u.mem (vm + 296) 8 = 1 →
      PushSequenceCalls p live respond m old fs vm main bp ra g u 2

/-- The two linked Step calls are separated by the first conversion.
The second DropN and optional final rejection precede the public RET. -/
def SplitPushReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm bp ra g : Word) (start : State) (verdict : Bool) : Prop :=
  ∃ during u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u ∧
    u.pc = btcdAMD64EngineStepBase ∧ readLE u.mem (vm + 152) 8 = 1 ∧
    readLE u.mem (vm + 296) 8 = 1 ∧
    PushSequenceReturn p live respond m old fs vm bp ra g u 2 verdict

/-- The checked path from Execute entry takes two alternate-stack
conversions and tests only the second script's item at the public return. -/
theorem FirstPush.executeSplitPush
    (req : FirstPush p live m old fs vm main (r 5) ra (r 14) script sig sigCap.toNat
      first [] s u)
    (h : Success p live old fs vm pair m r script (word sig.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (src : ParseInput p live m old (r 14) script sigCap sig)
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (clear : Clear old vm 440) (free : StackClear live old) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (link : ra.toNat < 2 ^ 47) (length : r 3 = word pk.length)
    (nonempty : 0 < sig.length) (lock : Spend.PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (calls : SplitPushCalls p live respond m old fs vm pair main (r 5) ra (r 14) (invoke s ra)) :
    SplitPushReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra)
      (Script.castToBool second.data) := by
  obtain ⟨during, regions, runtime, later⟩ := calls
  obtain ⟨valid, _, _, pos, size⟩ := lock.singleRead
  have nz : r 3 ≠ 0 := length.symm ▸ nonzeroScript valid pkSmall
  obtain ⟨t, via, ready, plain, policy, _, item⟩ :=
    req.switch h env images image src ctx code clear free headers outside drop regions runtime clean
      nonempty sigSmall length nz valid lock.parses
  have depth : readLE t.mem (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc, word] using ready.header.2.1
  have pc := ready.entry.1
  have idx := ready.context.1
  have response := later t via pc idx depth
  obtain ⟨v, w, done⟩ := ready.splitStack plain policy item h env images image src ctx code
    free clear outside lock pkSmall
  exact ⟨during, t, via, pc, idx, depth, done.finish ready.entry.2.2.2.2.1
    ready.entry.2.2.2.2.2.1 h env images image ctx clear free outside drop checks
    pkSmall pos size link response⟩

end BtcLean.Impl.ISA.X86.Execute

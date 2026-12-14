import BtcLean.Impl.ISA.X86.ExecutePushWrites
import BtcLean.Impl.ISA.X86.ExecutePushItems

/-!
  # The x86-64 engine between data pushes

  The execution prefix ends at the return from executeOpcode.
  The opcode index still names the last token executed, while
  the cursor already points to the suffix.

  Checked claims:
  * The first successful push establishes this state with one item.
  * The linked read ties the next cursor to the remaining script.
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

/-- At the return to Step, each executed token has its own stack
slot. The last call has a checked read and dispatch return, with
no charged operations and a possibly empty suffix. -/
def PushStage (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8) (cap : Nat)
    (tokens : List Script.Token) (rest : List UInt8) (w : State) : Prop :=
  PushItems p w.mem main data bytes.length cap tokens ∧
  ∃ prior token t u, tokens = prior ++ [token] ∧ t.fsBase = fs ∧ t.regs 14 = g ∧
    PushContext t.mem vm index ∧
    ReadOpcode p t (child old) vm data bytes (pushWidth prior) cap token rest
      (word prior.length) 0 u ∧
    CheckedTrace p u w ∧
    PushAfter p live m old vm main bp ra data bytes (pushWidth prior) cap prior.length
      token (word prior.length) 0 t u w

/-- The encoded width of the executed tokens locates exactly
the suffix returned by the last read. -/
theorem PushStage.suffix
    (stage : PushStage p live m old fs vm main bp ra g data index bytes cap tokens rest w) :
    bytes.drop (pushWidth tokens) = rest := by
  obtain ⟨_, _, _, _, _, rfl, _, _, _, path, _⟩ := stage
  rw [pushWidth_append]
  exact path.suffix

/-- Execute reaches the state after one data push on the script
selected by the constructor.
All reads outside the frame, stack array and updated engine fields
retain their original values. -/
theorem FirstPush.stageFramed
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    CheckedArrives p (invoke s ra) (fun w => PushFrame (child old) vm main s.mem w.mem ∧
      PushControl vm s.mem w.mem ∧
        PushStage p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat [token] rest w) := by
  obtain ⟨t, initial, entry, path, _, w, run, _, last, done, saved, err, kept⟩ := first
  have item := done.item path ctx.fits
  have empty : PushItems p w.mem main data bytes.length capacity.toNat [] := by
    intro i hi
    simp at hi
  have fields := entry.pushContext h image code free clear
  obtain ⟨_, _, _, _, thread, tls, _, _, mem⟩ := entry
  have frame : Framed s.mem t.mem (child old) 440 := by
    rw [mem]
    exact beforeStep_framed _ _ _ _ _
  have before : PushControl vm s.mem t.mem :=
    ⟨frame _ _ ((separate clear).field 0 4 (by decide)),
      frame _ _ ((separate clear).field 82 1 (by decide)),
      frame _ _ ((separate clear).field 392 8 (by decide))⟩
  have engine := (returnedFrame h).engine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have away := items.apart (engine.protectedSpan.mono fun _ ha => Or.inl ha)
  have after := (done.fields path (away.storeField 0 24 (by decide)) (separate clear) fields).2
  exact ⟨by change btcdAMD64ExecuteBase.toNat < 2 ^ 47; decide, w,
    (initial.trans path.trace).trans (run.tail last), (PushFrame.start frame).trans
      (done.frame path (by decide)), before.trans after, empty.append item,
    [], token, t, u, rfl, tls, thread, fields, path, run.tail last, done, saved, err, kept, item⟩

/-- Execute reaches the state after one data push on the script
selected by the constructor.
The flags, P2SH marker and witness field are preserved as well. -/
theorem FirstPush.stageWith
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    CheckedArrives p (invoke s ra) (fun w => PushControl vm s.mem w.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data
        (if len = 0 then 1 else 0) bytes capacity.toNat [token] rest w) := by
  obtain ⟨pc, w, run, _, record⟩ := first.stageFramed h image ctx code free clear
  exact ⟨pc, w, run, record⟩

/-- Execute reaches the state after one data push on the script
selected by the constructor. -/
theorem FirstPush.stage
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token rest s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440) :
    CheckedArrives p (invoke s ra) (PushStage p live m old fs vm main (r 5) ra (r 14)
      data (if len = 0 then 1 else 0) bytes capacity.toNat [token] rest) := by
  obtain ⟨pc, w, run, _, stage⟩ := first.stageWith h image ctx code free clear
  exact ⟨pc, w, run, stage⟩

end BtcLean.Impl.ISA.X86.Execute

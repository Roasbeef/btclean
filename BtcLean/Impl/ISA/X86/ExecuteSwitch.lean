import BtcLean.Impl.ISA.X86.ExecuteSwitchReady

/-!
  # The x86-64 switch from a sole unlocking push to the locking script

  Checked claims:
  * After the unlocking push the live Step checks the end cursor and
    calls DropN. Its error conversion is the only external response.
  * The next Step starts on the locking slice with one inherited item,
    empty execution context, reset counters and a fresh tokenizer.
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

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- A nonempty legal script has nonzero machine length. -/
theorem nonzeroScript (pos : 0 < bytes.length) (bound : bytes.length ≤ 10000) :
    word bytes.length ≠ 0 := by
  intro equal
  have size := congrArg BitVec.toNat equal
  simp [word] at size
  omega

/-- The checked unlocking push, alternate-stack error, Step return
and loop reentry reach byte zero of the supplied locking script. -/
theorem FirstPush.switch
    (req : FirstPush p live m old fs vm main (r 5) ra (r 14) script bytes sigCap.toNat
      token [] s u)
    (h : Success p live old fs vm pair m r script (word bytes.length) sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (code : DispatchImages p live old m)
    (clear : Clear old vm 440) (free : StackClear live old) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (regions : SwitchLive live protect old vm pair main)
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (length : r 3 = word pk.length) (nz : r 3 ≠ 0) (valid : 0 < pk.length)
    (parsed : Spend.Parses pk) :
    ∃ v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) v ∧
      PushReady live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk 0 (r 1).toNat 1 0 0 v ∧
      Plain v.mem vm 1 ∧ CleanOff v.mem vm ∧ readLE v.mem (vm + 168) 8 = 0 ∧
      PushItem p v.mem main script bytes.length 0 sigCap.toNat 0 token := by
  obtain ⟨t, path, entry, read, _, w, run, _, last, done, saved, err, kept⟩ := req
  have post : PushAfter p live m old vm main (r 5) ra script bytes 0 sigCap.toNat 0
      token 0 0 t u w := ⟨done, saved, err, kept, done.item read first.fits⟩
  have fields := SwitchFields.ofFirst post entry read h (nonzeroScript nonempty bound) clean
    image code free clear headers outside
  have obj := returnedFrame h
  have apart := (obj.array.apart obj.engine.protectedSpan).flip
  have access := StepAccess.ofParseInput env images image second obj.engine free clear
  have space := PushSpace.ofReturned (.of h) env image second outside
  obtain ⟨_, _, _, empty, _, depth, _⟩ := fields.context
  obtain ⟨_, a, finish, call⟩ := post.singleDrop read entry.2.2.2.2.1 entry.2.2.2.2.2.1
    obj.engine env images first bound (by decide) depth empty
  have trace := ((path.trans read.trace).trans (run.tail last)).trans finish
  obtain ⟨b, via, dropped, keep⟩ := call.afterLive trace kept obj.engine env
    (frameAccess image second) drop regions.1 free runtime
  obtain ⟨inputs, retained, item⟩ := fields.dropped regions kept post.item first free clear headers
    outside space.away apart obj.engine keep
  have method := images.method.after retained
  have loop := images.loop.after retained
  obtain ⟨_, v, enter, lock⟩ := switchAt dropped access obj.engine.2.1 obj.array.1.2.1 apart
    method.1 loop.1 loop.2.1 inputs.saved inputs.plain inputs.array inputs.slice nz
    inputs.version inputs.dest space.flag (env.after retained).disabled
  rw [length] at inputs lock
  exact ⟨v, via.append enter, lock.ready inputs obj.engine env image second first retained item
    free access outside space.away valid parsed⟩

end BtcLean.Impl.ISA.X86.Execute

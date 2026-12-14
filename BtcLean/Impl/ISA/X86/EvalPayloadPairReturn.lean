import BtcLean.Impl.ISA.X86.EvalPayloadRetire

/-!
  # The x86-64 interpreter frame after publication

  The return restores the interpreter's registers and publishes the
  new header. Every retained field is read outside the helper frame
  and the main vector, including the two nonempty byte strings.

  Checked claims:
  * The second insertion returns with both items and the advanced cursor.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

variable {array address : Word} {w : State}

/-- A protected byte outside the helper frame and output survives the call. -/
theorem Copied.byte {stack : Word} {i : Nat} (keep : Copied live low stack m out)
    (span : Span live a n) (frame : DisjointRead (low + 16) 112 a n)
    (away : DisjointRead stack 24 a n) (hi : i < n) :
    out (a + word i) = m (a + word i) := by
  have same := keep _ _ (span.field i 1 (by omega)) (frame.field i 1 (by omega))
    (away.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The helper cannot overwrite live executable code. -/
theorem Copied.mapped {code : Array (BitVec 8)} (keep : Copied live low (r 7) m out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (text : Mapped a code m) (exec : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code out :=
  fun i hi => (keep.byte span (Output.narrow (textAway env.copy.write exec) (by decide))
    (textAway env.copy.output.2.2.1 exec) hi).trans (text i hi)

/-- The checked helper return restores the caller's frame, both
payloads, the advance by the second token and the current reader.
The old array need not contain the first header any more. -/
theorem AtAppend.installed
    (state : AtAppend p live base sp low fs err canary ret data stop cursor dest fresh
      ptr k cap r bytes token m u)
    (call : AppendCall base sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (fetch : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size)
    (storage : DataAllocation live p ptr bytes.length) (fits : token.data.length ≤ cap)
    (post : StackCopy.Appended (keeping live ptr dest bytes.length cap) u.regs (low + 16)
      fs fresh array address 1 u.mem token.data w) :
    Installed p live base sp low fs err ret stop cursor dest ptr array address cap r
      bytes token m w := by
  obtain ⟨env, image, reader, frame, link, nextAt, _, buffer, vec⟩ := state
  obtain ⟨_, _, top, bp, stack, dst, _, src, obj, _⟩ := call
  obtain ⟨pc, tls, restored, header, second, moved, holds⟩ := post
  rw [src] at vec
  rw [dst] at header holds
  have copy : Copied live low (r 7) u.mem w.mem :=
    fun a n span => holds a n (span.mono fun _ h => .inl (.inl h))
  have retained : Copied (keeping live ptr dest bytes.length cap) low (r 7) u.mem w.mem :=
    holds
  have slot := copy.slot env.reserved env.copy.depth
  have key := env.copy.key
  have guard := copy _ _ key.1 (key.2.2.2.1.storeField 16 112 (by decide)) key.2.2.2.2
  have current : Retained p w.mem sp fs ret r := frame.saved.after
    (fun off _ hi => slot off 8 (by omega)) guard (slot _ _ (by decide))
  have elem : Output.Header w.mem array ptr (ptr + word bytes.length)
      (ptr + word bytes.length) := by
    simpa [word] using moved 0 (by decide) ptr (ptr + word bytes.length)
      (ptr + word bytes.length) (by simpa [word] using frame.item.1)
  have buf : DataAllocation (withBuffer live ptr bytes.length) p dest cap :=
    freshPrior buffer (fun _ h => h.imp_left .inl)
  have temporary : DataAllocation live p dest cap := freshPrior buf (fun _ h => .inl h)
  have saved : Output.Holds w.mem (sp + 288#64) dest (dest + word cap) token.data := by
    refine ⟨vec.1.after ?_, ?_⟩
    · intro i hi
      rw [BitVec.add_assoc]
      apply slot
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    intro i hi
    exact (retained.byte (bufferLive buf)
      (Output.narrow (temporary.apart env.copy.frame).flip (by decide))
      (temporary.apart env.copy.output.1).flip (lt_of_lt_of_le hi fits)).trans (vec.2 i hi)
  refine ⟨pc.trans link, tls, ?_, restored.2.2.1.trans bp, restored.2.1.trans stack,
    restored.2.2.2.1.trans obj, copy.mapped env image exec env.reserved.image,
    copy.mapped env reader fetch env.reader,
    copy.mapped env env.release.2.1 env.release.2.2 env.release.1, current, ?_,
    (slot _ _ (by decide)).trans frame.slot, (slot _ _ (by decide)).trans frame.one,
    (slot _ _ (by decide)).trans frame.alt, (slot _ _ (by decide)).trans frame.endAlt,
    ?_, ?_, ?_, ?_, ?_, ?_, (slot _ _ (by decide)).trans frame.stack,
    (slot _ _ (by decide)).trans frame.last, (slot _ _ (by decide)).trans nextAt,
    saved, header, ⟨elem, ?_⟩, second, ?_⟩
  · rw [restored.1, top, env.copy.depth, BitVec.add_assoc]
    rfl
  · simp (disch := decide) only [References, slot]
    exact frame.refs
  · rw [slot _ _ (by decide), frame.active]
  · rw [slot _ _ (by decide), frame.depth]
  · rw [slot _ _ (by decide), frame.count]
  · rw [slot _ _ (by decide), frame.position]
  · rw [slot _ _ (by decide), frame.policy]
  · rw [slot _ _ (by decide), frame.version]
  · intro i hi
    exact (retained.byte ((bufferLive storage).mono (fun _ h => .inl h))
      (Output.narrow (storage.apart env.copy.frame).flip (by decide))
      (storage.apart env.copy.output.1).flip hi).trans (frame.item.2 i hi)
  intro a n outside gap
  exact (copy _ _ outside.1 (outside.2.1.storeField 16 112 (by decide)) outside.2.2).trans
    (frame.prior _ _ outside gap)

/-- The script object still has its original storage mode, and
the remaining byte range starts after both complete encodings. -/
theorem Installed.remaining {other : Script.Token}
    (post : Installed p live base sp low fs err ret stop (data + word token.byteSize)
      dest ptr array address cap r token.data other m w)
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (nextRead : Script.Token.read next rest = some (other, suffix)) :
    EndAt w.mem (r 6) stop ∧
      ScriptRange w.mem (data + word token.byteSize + word other.byteSize) stop suffix := by
  have field {a : Word} {n : Nat} (region : Numeric.Outside live low (r 7) a n)
      (safe : Numeric.SeparateData r sp err a n) (i j : Nat) (fits : i + j ≤ n) :
      readLE w.mem (a + word i) j = readLE m (a + word i) j :=
    (post.prior _ _ (region.field i j fits) (safe.1.field i j fits)).trans
      (pending_read m (safe.2.field i j fits))
  have view : ScriptRange w.mem data stop (op :: tail) := by
    apply prog.view.after
    intro i hi
    have eq := field env.script prog.script i 1 (by omega)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have ptr : readLE w.mem (r 6) 8 = readLE m (r 6) 8 := by
    simpa [word] using field object prog.object 0 8 (by decide)
  have storage : Storage w.mem (r 6) data (op :: tail).length := by
    unfold Storage
    erw [ptr, field object prog.object 28 4 (by decide)]
    exact prog.storage
  obtain ⟨_, _, tailEq, count⟩ := Script.Token.read_consumes parse
  obtain ⟨_, _, restEq, length⟩ := Script.Token.read_consumes nextRead
  have first : ScriptRange w.mem (data + word token.byteSize) stop (next :: rest) := by
    rw [tailEq]
    exact view.drop (by omega)
  refine ⟨storage.endAt view, ?_⟩
  rw [restEq]
  exact first.drop (by omega)

end BtcLean.Impl.ISA.X86.Eval.Payload

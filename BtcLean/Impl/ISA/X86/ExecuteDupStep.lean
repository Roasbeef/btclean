import BtcLean.Impl.ISA.X86.ExecuteDupAfter

/-!
  # One checked OP_DUP step on a live x86-64 stack

  The byte position, opcode index, charge count and stack depth
  vary independently. The item may have come from another script.

  Checked claims:
  * At a live OP_DUP with depth 1 through 1,000 and fewer than
    201 preceding counted opcodes, Step reaches its depth test.
  * Both top slots point at the original immutable bytes. The
    previous headers and protected caller data remain unchanged.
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

/-- The nonempty stack and charged opcode pass through the linked
reader, dispatch and DupN call. Both headers reference the original
top item at the return to Step, before the depth test. -/
theorem PushReady.dup {source sourceCap sigLen : Word}
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
      (d + 1) ordinal (word count) t)
    (item : PushItem p t.mem main source sig.length start sourceCap.toNat d token)
    (src : ParseInput p live m old (r 14) source sourceCap sig)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity bytes)
    (code : DispatchImages p live old m)
    (helper : Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size))
    (deep : DupFrame p live old vm main 1003)
    (room : (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d + 1 ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = 118) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p t (child old) vm (r 0) bytes pos capacity.toNat dupToken
        (bytes.drop (pos + 1)) ordinal (word count) u ∧
      Returns p u (fun w =>
        DupAfter live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
          d count ordinal (sliceBase source start sourceCap.toNat token.opcode)
          (word token.data.length) (sliceCapacity start sourceCap.toNat token.opcode) t u w ∧
        PushItem p w.mem main source sig.length start sourceCap.toNat d token ∧
        PushItem p w.mem main source sig.length start sourceCap.toNat (d + 1) token) := by
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space : PushSpace p (child old) vm main (r 0) bytes.length (d + 1) 1003 :=
    { PushSpace.ofReturned h env image ctx outside with room := by omega }
  obtain ⟨parsed, u, path⟩ := ready.readDup images image ctx access bound op
  have gap := separate clear
  have keep : Preserved live old 296 m u.mem := fun a k alive away =>
    (path.kept (separate (free a k alive away))
      ((engine.apart alive).storeField 176 88 (by decide))).trans (ready.kept a k alive away)
  have prior := item.keep src ready.kept keep (by
    intro off k fits
    have covered : off + k ≤ 24 * 1003 := by omega
    exact path.kept (outside.flip.field off k covered)
      ((space.away.flip.storeField 176 88 (by decide)).field off k covered))
  obtain ⟨⟨_, _, _, alt, tap, cond, minimal⟩, _, head, cnt⟩ :=
    path.dupContext gap ready.context ready.header
  have call := path.dupCall
  rw [ready.entry.2.2.2.2.1, ready.entry.2.2.2.2.2.1] at call
  obtain ⟨before, w, trace, decode, last, done, charged⟩ :=
    call.dup charge depth engine env (frameAccess image ctx) code helper deep space free clear
      keep room tap ⟨cnt, cond, alt, minimal⟩ head prior.header
  have post := done.after charged ready path h env image ctx space deep free gap keep
  have oldTop := item.keep src ready.kept post.kept post.previous
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, duplicate⟩ := done
  exact ⟨parsed, u, path, before, w, trace, decode, last, post, oldTop,
    ⟨duplicate, oldTop.source, oldTop.readable, oldTop.contents⟩⟩

end BtcLean.Impl.ISA.X86.Execute

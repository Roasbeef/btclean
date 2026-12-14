import BtcLean.Impl.ISA.X86.ExecuteCountedFrame

/-!
  # A linked x86-64 Step through the counted opcode jump

  Checked claims:
  * The opcode comes from the original script. The linked jump
    selects the handler and preserves the prior stack slots.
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

/-- A checked opcode test on any preserved input lets Step read
and charge the active instruction before dispatch. -/
theorem PushReady.enterCountedUsing {sigLen : Word}
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
      d ordinal (word count) t)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = byte) (lo : 96 < byte.toNat)
    (legal : byte.toNat ≠ 101 ∧ byte.toNat ≠ 102) (ordinary : byte.toNat ≠ 171)
    (gate : ∀ {out}, Preserved live old 296 m out → EnabledAt p byte out) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p t (child old) vm (r 0) bytes pos capacity.toNat ⟨byte, []⟩
        (bytes.drop (pos + 1)) ordinal (word count) u ∧
      CheckedArrives p u (AtCounted live m old fs vm main (r 5) ra (r 14) (r 0) index bytes
        pos capacity.toNat d count ordinal byte t u) := by
  have bare : Script.Token.lengthFieldSize byte = 0 := by
    unfold Script.Token.lengthFieldSize
    clear op
    split_ifs <;> first | rfl | subst byte; revert lo; decide
  have single : BtcLean.Impl.Btcd.RiscV.OpcodeTable.width byte = 1 := by
    simp [BtcLean.Impl.Btcd.RiscV.OpcodeTable.width, Script.Token.directPushLength,
      bare, show ¬byte.toNat ≤ 75 by omega]
  have one : (⟨byte, []⟩ : Script.Token).byteSize = 1 := by simp [Script.Token.byteSize, bare]
  have engine := (returnedFrame h).engine
  have access := StepAccess.ofParseInput env images image ctx engine free clear
  have space := PushSpace.ofReturned h env image ctx outside
  obtain ⟨parsed, u, path⟩ := ready.readOne images image ctx access bound op single
  have gap := separate clear
  have keep : Preserved live old 296 m u.mem := fun a k alive away =>
    (path.kept (separate (free a k alive away))
      ((engine.apart alive).storeField 176 88 (by decide))).trans (ready.kept a k alive away)
  obtain ⟨⟨_, _, _, alt, tap, cond, minimal⟩, _, _, cnt⟩ :=
    path.readContext gap ready.context ready.header
  have call := path.oneCall single
  rw [ready.entry.2.2.2.2.1, ready.entry.2.2.2.2.2.1] at call
  obtain ⟨initial, w, run, handler⟩ :=
    call.countedUsing (fun kept => countEnabled charge lo legal ordinary (gate kept)) engine env
      (frameAccess image ctx) code free clear keep tap ⟨cnt, cond, alt, minimal⟩
  exact ⟨parsed, u, path, initial, w, run,
    handler.countedFields ready path one engine env image ctx space free gap keep depth⟩

/-- An enabled counted opcode in the indicated ranges, excluding
OP_CODESEPARATOR, reaches its indexed handler with the stack intact. -/
theorem PushReady.enterCounted {sigLen : Word}
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
      d ordinal (word count) t)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = byte) (lo : 96 < byte.toNat)
    (range : byte.toNat ≤ 125 ∨ 154 ≤ byte.toNat)
    (legal : byte.toNat ≠ 101 ∧ byte.toNat ≠ 102) (ordinary : byte.toNat ≠ 171) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p t (child old) vm (r 0) bytes pos capacity.toNat ⟨byte, []⟩
        (bytes.drop (pos + 1)) ordinal (word count) u ∧
      CheckedArrives p u (AtCounted live m old fs vm main (r 5) ra (r 14) (r 0) index bytes
        pos capacity.toNat d count ordinal byte t u) := by
  apply ready.enterCountedUsing h env images image ctx code free clear outside bound charge
    depth op lo legal ordinary
  intro out _
  exact enabledRange range

end BtcLean.Impl.ISA.X86.Execute

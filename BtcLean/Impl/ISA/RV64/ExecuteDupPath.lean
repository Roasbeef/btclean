import BtcLean.Impl.ISA.RV64.ExecuteDupReturn

/-!
  # The RV64 OP_DUP path after Next

  The record byte comes from the table tracked by the successful
  tokenizer read. The charge uses the prior count recorded by Step.

  Checked claims:
  * The dispatcher receives the actual token and charged count.
  * A read of OP_DUP reaches both linked calls, copies the actual
    top header and resumes Step with nil and one additional charge.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

variable {size : Nat}

/-- For an eligible counted byte and a prior charge below 201,
the live opcode record and counter feed the checked dispatch. -/
theorem ReadPath.chargePassing
    (path : ReadPath p (sp + 176) vm g data bytes pos size ordinal count token rest s t)
    (lo : 96 < token.opcode.toNat)
    (range : (token.opcode.toNat ≤ 125 ∨ 154 ≤ token.opcode.toNat) ∨
      135 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 140)
    (legal : token.opcode.toNat ≠ 101 ∧ token.opcode.toNat ≠ 102)
    (plain : token.opcode.toNat ≠ 171) (limit : count < 201)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode t.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (h : PushStack p sp vm main d n)
    (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (apart : DisjointRead vm 440 btcdRV64OpcodesBase (256 * 32))
    (fields : PushFields t.mem vm index) :
    CheckedArrives p t (CountedDispatch t.mem (sp + 104) vm g data pos size count token) := by
  obtain ⟨_, _, u, _, _, _, _, _, _, _, call, post⟩ := path
  have same : t.mem = u.mem := call.2.2.2.2.2.2.2.2.2.1
  rw [← same] at call
  obtain ⟨_, published, _, _, _, charged, _⟩ := post
  have input := published.2.2.1
  have high : (readLE t.mem (g + 16) 8).toNat < (sp + 176).toNat := by
    have upper := h.write.1
    rw [BitVec.toNat_add] at room ⊢
    change _ < (sp.toNat + 104) % 2 ^ 64 at room
    change _ < (sp.toNat + 176) % 2 ^ 64
    omega
  have write := h.write.field 104 104 (by decide)
  have align := (Spend.rvSlot (off := 104) (n := 8) h.write h.align
    (by decide) (by decide) (by decide)).1
  obtain ⟨_, _, tap, cond, minimal, _⟩ := fields
  rcases range with outer | middle
  · exact call.countedInRange code method (pushCodeApart write method) write align
      (by rw [BitVec.add_assoc]; rfl) guard high h.engine h.update h.aligned
      (h.clear.storeField 104 104 (by decide)) (recordAccess table token.opcode)
      (recordApart (records.storeField 104 104 (by decide)) token.opcode)
      (by rw [readByte, (input.live.2 token.opcode).1]) (recordApart apart token.opcode)
      tap cond minimal charged limit lo outer legal plain
  exact call.countedPassing code method (pushCodeApart write method) write align
      (by rw [BitVec.add_assoc]; rfl) guard high h.engine h.update h.aligned
      (h.clear.storeField 104 104 (by decide)) (recordAccess table token.opcode)
      (recordApart (records.storeField 104 104 (by decide)) token.opcode)
      (by rw [readByte, (input.live.2 token.opcode).1]) (recordApart apart token.opcode)
      tap cond minimal charged limit lo (.inr middle) legal plain

/-- For an eligible counted byte and a prior charge below 201,
the live opcode record and counter feed the checked dispatch. -/
theorem ReadPath.charge
    (path : ReadPath p (sp + 176) vm g data bytes pos size ordinal count token rest s t)
    (lo : 96 < token.opcode.toNat) (range : token.opcode.toNat ≤ 125 ∨ 154 ≤ token.opcode.toNat)
    (legal : token.opcode.toNat ≠ 101 ∧ token.opcode.toNat ≠ 102)
    (plain : token.opcode.toNat ≠ 171) (limit : count < 201)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode t.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (h : PushStack p sp vm main d n)
    (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (apart : DisjointRead vm 440 btcdRV64OpcodesBase (256 * 32))
    (fields : PushFields t.mem vm index) :
    CheckedArrives p t (CountedDispatch t.mem (sp + 104) vm g data pos size count token) :=
  path.chargePassing lo (.inl range) legal plain limit code method h guard room table records
    apart fields

/-- OP_DUP uses the linked opcode record from the original successful
read and the independent stack header after that read. -/
theorem ReadPath.dup
    (path : ReadPath p (sp + 176) vm g data bytes pos size ordinal count token rest s t)
    (op : token.opcode = 118) (bound : d + 1 ≤ 1000) (limit : count < 201)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode t.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode t.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (image : Mapped btcdRV64DupNBase btcdRV64DupN t.mem)
    (text : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (h : PushStack p sp vm main (d + 1) n) (deep : DupFrame p sp vm main n)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8) (obj : DisjointRead vm 440 (g + 16) 8)
    (room : (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (extra : (readLE t.mem (g + 16) 8).toNat < (dupBase sp + 128).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (apart : DisjointRead vm 440 btcdRV64OpcodesBase (256 * 32))
    (fields : PushFields t.mem vm index)
    (header : SliceAt t.mem (vm + 288) main (word (d + 1)) (word n))
    (elem : SliceAt t.mem (StackPush.slot main d) value len cap) :
    CheckedArrives p t (DupReturned t.mem sp vm main g (sliceBase data pos size token.opcode)
      count (d + 1) value len cap) := by
  obtain ⟨v, run, req⟩ := path.charge (by rw [op]; decide) (by rw [op]; decide)
    (by rw [op]; decide) (by rw [op]; decide) limit code method h guard room table records
    apart fields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  have input := post.2.1.2.2.1
  obtain ⟨w, finish, result⟩ := req.dup op bound
    (run.mapped code method.2) method (run.mapped mapped ex.2) ex
    (run.mapped image text.2) text h deep guard outside obj room extra table records
    input.disabled header elem
  exact ⟨w, run.trans finish, result⟩

end BtcLean.Impl.ISA.RV64.Execute

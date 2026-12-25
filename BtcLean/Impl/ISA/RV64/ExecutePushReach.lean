import BtcLean.Impl.ISA.RV64.ExecutePushDispatch

/-!
  # Dispatch of direct pushes and PUSHDATA from RV64 Step

  Step receives the active engine with its own opcode position,
  operation count and byte cursor. Next produces the live record and
  the exact slice from the independent read. The prologue's two
  stores miss the script, record, engine and caller link.

  Checked claims:
  * The record and every nonempty payload lie outside any frame
    disjoint from the opcode table and script, respectively.
  * For opcodes 1 through 78 carrying up to 520 bytes, Step reaches
    the linked dispatcher with the tokenizer's slice unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- Protecting the whole table protects the first byte of every
record as read by executeOpcode and dispatchOpcode. -/
theorem recordApart {n : Nat}
    (table : DisjointRead bp n btcdRV64OpcodesBase (256 * 32)) (op : UInt8) :
    DisjointRead bp n (record btcdRV64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have row := table.field (op.toNat * 32) 1 (by omega)
  rw [record, eq]
  rw [BitVec.ofNat_mul] at row
  exact row

/-- All bytes of a successfully read push lie inside the script,
including pushes with multi-byte length fields. -/
theorem ReadPath.payloadApart {n : Nat}
    (path : ReadPath p sp vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p sp vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (clear : DisjointRead bp n data bytes.length) :
    DisjointRead bp n (sliceBase data pos cap token.opcode) token.data.length := by
  by_cases posLen : 0 < token.data.length
  · have ptr := (path.payload layout inside fits limit parsed posLen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, call, post⟩ := path
    obtain ⟨_, _, _, _, _, _, base, _⟩ := call
    have consumed := post.1
    unfold Script.Token.byteSize at consumed
    rw [← base, ptr]
    exact clear.field _ _ (by omega)
  intro i h
  omega

/-- Starting at any represented Step position, a direct or prefixed
push in the active legacy context passes the live record and exact
slice to dispatchOpcode without incrementing the operation count. -/
theorem ReadPath.dispatch
    (path : ReadPath p sp vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p sp vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead bp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable bp 104) (align : bp.toNat % 8 = 0)
    (top : bp + 72 = sp) (room : (readLE s.mem (g + 16) 8).toNat < sp.toNat)
    (guard : DisjointRead vm 440 (g + 16) 8) (link : Apart (Next.frame sp) (g + 16) 8)
    (clear : DisjointRead bp 104 vm 440)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead bp 104 btcdRV64OpcodesBase (256 * 32))
    (outside : DisjointRead bp 104 data bytes.length)
    (context : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (small : token.opcode.toNat ≤ 96) (bounded : token.data.length ≤ 520) :
    CheckedArrives p t (PushDispatch t.mem bp vm g data pos cap token) := by
  have image := path.trace.mapped mapped ex.2
  have sep := path.payloadApart layout inside fits limit parsed outside
  obtain ⟨_, _, u, _, _, _, _, _, _, _, call, post⟩ := path
  have same : t.mem = u.mem := call.2.2.2.2.2.2.2.2.2.1
  rw [← same] at call
  obtain ⟨_, published, _, _, _, _, _, _, _, _, effects⟩ := post
  have live := published.2.2.1.live
  apply call.dispatch image ex safe write align top layout.guard _ layout.engine layout.align
    clear (recordAccess table token.opcode) (recordApart records token.opcode) _ sep _ _ _
    small bounded
  · rw [effects.keep layout.guardAway link (guard.storeField 176 88 (by decide))]
    exact room
  · rw [readByte, (live.2 token.opcode).1]
  · exact (effects.keep (layout.apart.field 424 8 (by decide)) (layout.link.field 424 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans context
  · exact (effects.keep (layout.apart.field 360 8 (by decide)) (layout.link.field 360 8 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans depth
  · exact (effects.keep (layout.apart.field 312 1 (by decide)) (layout.link.field 312 1 (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans minimal

end BtcLean.Impl.ISA.RV64.Execute

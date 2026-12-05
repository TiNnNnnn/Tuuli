SELECT c.id
FROM dedup_left AS c
WHERE EXISTS (
    SELECT 1 FROM dedup_right AS p
    WHERE c.id = p.id AND c.id + p.id > 0
)
ORDER BY c.id;

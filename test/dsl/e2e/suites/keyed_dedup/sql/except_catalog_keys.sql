SELECT k, v FROM dedup_keys_left
EXCEPT
SELECT k, v FROM dedup_keys_right;
